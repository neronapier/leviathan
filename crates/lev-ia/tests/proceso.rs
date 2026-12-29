//! El proceso de verdad con un `llama-server` fingido: arranca, contesta, se cancela, y al acabar no queda nada abierto.
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::LazyLock;
use std::time::{Duration, Instant};

static LLAMA: LazyLock<PathBuf> = LazyLock::new(|| {
    let r = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("llama-fingido-{}{}", std::process::id(), std::env::consts::EXE_SUFFIX));
    assert!(Command::new("rustc").args(["--edition", "2024", "-o"]).arg(&r).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fingido/llama.rs")).status().expect("hace falta rustc").success());
    r
});
struct Ia { h: Child, r: BufReader<std::process::ChildStdout>, modelo: PathBuf }
impl Ia {
    fn nueva(modo: &str) -> Self {
        let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("m{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let modelo = d.join(format!("{modo}.gguf"));
        std::fs::write(&modelo, "GGUF").unwrap();
        let mut h = Command::new(env!("CARGO_BIN_EXE_leviathan-ia")).arg("servir").arg("--servidor").arg(&*LLAMA).arg("--modelo").arg(&modelo).env("LLAMA_ARG_HOST", "0.0.0.0").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let r = BufReader::new(h.stdout.take().unwrap());
        Self { h, r, modelo }
    }
    fn lee(&mut self) -> Value { let mut l = String::new(); self.r.read_line(&mut l).unwrap(); serde_json::from_str(&l).unwrap_or_default() }
    fn di(&mut self, v: Value) { let _ = writeln!(self.h.stdin.as_mut().unwrap(), "{v}"); }
    fn pide(&mut self, id: u64) { self.di(json!({ "id": id, "sistema": "s", "texto": "t", "huecos": [{ "clave": "a", "clase": "nombre" }], "esfuerzo": "low", "pensar": 50 })) }
    fn llama(&self) -> Vec<String> { std::fs::read_to_string(format!("{}.pid", self.modelo.display())).unwrap().lines().map(String::from).collect() }
    /// Acaba solo en poco tiempo, y con él el servidor.
    fn acaba(&mut self) -> (Option<i32>, String) {
        let ini = Instant::now();
        let s = loop { if let Some(s) = self.h.try_wait().unwrap() { break s } assert!(ini.elapsed() < Duration::from_secs(5), "no acaba"); std::thread::sleep(Duration::from_millis(20)) };
        if cfg!(target_os = "linux") { let pid = &self.llama()[0]; assert!(!Path::new("/proc").join(pid).exists(), "queda abierto") }
        let mut e = String::new();
        self.h.stderr.take().unwrap().read_to_string(&mut e).unwrap();
        (s.code(), e)
    }
}

#[test]
fn contesta_y_al_cerrar_la_entrada_no_queda_nada() {
    let mut m = Ia::nueva("buena");
    let l = m.lee();
    assert_eq!((&l["listo"], &l["modelo"], &l["donde"]), (&json!(true), &json!("buena"), &json!("Una tarjeta")));
    m.pide(4);
    assert_eq!(m.lee(), json!({ "id": 4, "huecos": [{ "texto": "hola" }], "leidos": 7, "escritos": 9 }));
    m.di(json!("otra cosa"));
    assert!(m.lee()["error"].as_str().unwrap().contains("no se entiende"));
    let v = m.llama();
    // Solo para este equipo, con margen, y sin lo que el usuario tenga puesto para los suyos.
    for x in ["--host 127.0.0.1", "--fit-target 2816", "--ctx-size 16384", "--offline"] { assert!(v[1].contains(x), "{v:?}") }
    assert_eq!(v[2], r#"["LLAMA_API_KEY"]"#);
    drop(m.h.stdin.take());
    assert_eq!(m.acaba().0, Some(0));
}
#[test]
fn se_cancela_una_pregunta_y_se_sigue() {
    let mut m = Ia::nueva("lenta");
    m.lee();
    let ini = Instant::now();
    m.pide(1);
    std::thread::sleep(Duration::from_millis(200));
    m.di(json!({ "cancelar": 1 }));
    assert_eq!(m.lee(), json!({ "id": 1, "error": "cancelado", "leidos": 0, "escritos": 0 }));
    // Y si Leviathan se cierra a mitad de otra, también acaba.
    m.pide(2);
    std::thread::sleep(Duration::from_millis(200));
    drop(m.h.stdin.take());
    m.acaba();
    assert!(ini.elapsed() < Duration::from_secs(6));
}
#[test]
fn se_dice_como_va() {
    let mut m = Ia::nueva("avanza");
    assert_eq!(m.lee()["lento"], json!(false));
    m.pide(3);
    let (a, b, r) = (m.lee(), m.lee(), m.lee());
    assert_eq!(a, json!({ "id": 3, "avance": { "leido": 0.75, "escritos": 0 } }));
    assert_eq!(b, json!({ "id": 3, "avance": { "leido": 1.0, "escritos": 2 } }));
    assert_eq!(r["huecos"][0]["texto"], "hola");
    drop(m.h.stdin.take());
    m.acaba();
    // Un nombre suelto es el de esta carpeta, no uno del PATH.
    let o = Command::new(env!("CARGO_BIN_EXE_leviathan-ia")).current_dir(LLAMA.parent().unwrap()).arg("mirar").arg("--servidor").arg(LLAMA.file_name().unwrap()).arg("--modelo").arg(&m.modelo).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    // Mirar no carga nada.
    let o = Command::new(env!("CARGO_BIN_EXE_leviathan-ia")).arg("mirar").arg("--servidor").arg(&*LLAMA).arg("--modelo").arg(&m.modelo).output().unwrap();
    assert_eq!(serde_json::from_slice::<Value>(&o.stdout).unwrap(), json!({ "donde": "Una tarjeta", "lento": false, "porque": "" }));
}
#[test]
fn lo_que_falla_se_dice() {
    for (modo, dice) in [("redirige", "no se sigue"), ("corta", "sin sitio"), ("libre", "forma que se le pide"), ("error", "algo va mal"), ("tarde", "se acabó la memoria")] {
        let mut m = Ia::nueva(modo);
        m.lee();
        m.pide(1);
        let r = m.lee();
        assert!(r["error"].as_str().is_some_and(|e| e.contains(dice)), "{modo}: {r}");
        drop(m.h.stdin.take());
        m.acaba();
    }
    for (modo, dice) in [("no_carga", "unknown model architecture"), ("muere", "cerrado la conexión")] {
        let mut m = Ia::nueva(modo);
        m.lee();
        m.pide(1);
        let (c, e) = m.acaba();
        assert!(c == Some(1) && e.contains(dice), "{modo}: {e}");
    }
}
/// A un servidor abierto por otro no se le hace cargar nada, y no se sale de este equipo.
#[test]
fn con_un_servidor_abierto() {
    let s = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let en = format!("http://{}", s.local_addr().unwrap());
    std::thread::spawn(move || for mut c in s.incoming().flatten() {
        let mut b = [0; 4096];
        let n = c.read(&mut b).unwrap();
        let t = String::from_utf8_lossy(&b[..n]).into_owned();
        assert!(t.starts_with("GET /v1/models "), "{t}");
        let r = r#"{"data":[{"id":"uno","status":{"value":"unloaded"}},{"id":"dos","status":{"value":"loaded"}},{"id":"tres"}]}"#;
        write!(c, "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{r}", r.len()).unwrap();
    });
    let ia = |en: &str, nombre: Option<&str>| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_leviathan-ia"));
        c.args(["servir", "--direccion", en]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        if let Some(n) = nombre { c.args(["--nombre", n]); }
        let mut h = c.spawn().unwrap();
        // Con la entrada cerrada lo dejaría enseguida.
        let (e, mut t) = (h.stdin.take(), String::new());
        BufReader::new(h.stdout.take().unwrap()).read_line(&mut t).unwrap();
        drop(e);
        h.stderr.take().unwrap().read_to_string(&mut t).unwrap();
        h.wait().unwrap();
        t
    };
    assert!(ia(&en, Some("dos")).contains(r#""modelo":"dos""#));
    assert!(ia(&en, Some("uno")).contains("Cárgalo tú"));
    assert!(ia(&en, Some("cuatro")).contains("no tiene cuatro. Tiene: uno, dos, tres"));
    assert!(ia(&en, None).contains("di cuál"));
    assert!(ia("http://ejemplo.invalid:80", None).contains("sin nombres de equipo"));
    assert!(ia("http://10.0.0.1:80", None).contains("no es de este equipo"));
}
