//! Entradas truncadas y mutadas al azar: ni `panic` (tampoco los que se contienen por método) ni esperas sin fin.
mod comun;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static PANICOS: AtomicUsize = AtomicUsize::new(0);
static DONDE: Mutex<Vec<String>> = Mutex::new(Vec::new());

struct Azar(u64);
impl Azar {
    fn sig(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn hasta(&mut self, n: usize) -> usize {
        (self.sig() % n.max(1) as u64) as usize
    }
}

fn probar(d: &[u8], que: &str, peor: &mut (Duration, String)) {
    let antes = PANICOS.load(Ordering::SeqCst);
    let t = Instant::now();
    let r = std::panic::catch_unwind(|| {
        let _ = (lev_dotnet::paquete(d), lev_dotnet::lanzador(d), lev_dotnet::aviso(d));
        lev_dotnet::decompilar(d).map(|s| s.archivos.len())
    });
    let t = t.elapsed();
    if t > peor.0 {
        *peor = (t, que.into());
    }
    if r.is_err() || PANICOS.load(Ordering::SeqCst) != antes {
        if let Some(p) = std::env::var_os("LEVIATHAN_GUARDAR") {
            let _ = std::fs::write(std::path::Path::new(&p).join(que.replace(['/', ' '], "_")), d);
        }
        DONDE.lock().unwrap().push(que.into());
    }
}

#[test]
fn truncadas_y_mutadas() {
    let Some(sdk) = comun::sdk() else { return };
    std::panic::set_hook(Box::new(|i| {
        PANICOS.fetch_add(1, Ordering::SeqCst);
        DONDE.lock().unwrap().push(i.to_string());
    }));
    let casos: usize = std::env::var("CASOS").ok().and_then(|x| x.parse().ok()).unwrap_or(120);
    let semilla: u64 = std::env::var("SEMILLA").ok().and_then(|x| x.parse().ok()).unwrap_or(0x9E37_79B9_7F4A_7C15);
    let v = comun::ensamblados(&sdk.join("shared/Microsoft.NETCore.App"));
    let v: Vec<_> = v.into_iter().filter(|p| std::fs::metadata(p).is_ok_and(|m| (20_000..160_000).contains(&m.len()))).step_by(5).take(12).collect();
    assert!(!v.is_empty());
    // Los programas propios concentran máquinas de estados y clausuras: se toman de la otra prueba si ya se compilaron.
    let base = std::env::var_os("LEVIATHAN_MUESTRAS").map(std::path::PathBuf::from).unwrap_or_else(|| env!("CARGO_TARGET_TMPDIR").into()).join("lev-dotnet");
    let propios = ["rincones", "rincones2", "rincones3", "flujo", "asincronos", "clausuras", "iteradores", "moderno", "basico"].map(|n| base.join(format!("ida-{n}-Release/oa/{n}.dll")));
    // Los ofuscados ejercitan el cambio de nombres; el Webcil, su propia cabecera.
    let raros = ["ofus-rincones2/ilegales/oa/rincones2.dll", "ofus-asincronos/ilegales+flujo/oa/asincronos.dll", "ofus-cadenas/repetidos/oa/cadenas.dll", "ofus-visual/ilegales+flujo/oa/visual.dll", "formas/moderno.webcil", "ida-funcional-Release/oa/funcional.dll", "ida-cadenas-Release/oa/cadenas.dll", "unico/sal/basico"].map(|n| base.join(n));
    let v: Vec<_> = propios.into_iter().chain(raros).filter(|p| p.is_file()).chain(v).collect();
    let mut a = Azar(semilla);
    let mut peor = (Duration::ZERO, String::new());
    let mut n = 0;
    for p in &v {
        let d = std::fs::read(p).unwrap();
        let nombre = p.file_name().unwrap().to_string_lossy().to_string();
        // Zona de metadatos: donde una mutación llega más lejos.
        let meta = d.windows(4).position(|w| w == b"BSJB").unwrap_or(0);
        for i in 0..casos {
            let mut x = d.clone();
            let que = match i % 4 {
                0 => {
                    x.truncate(a.hasta(d.len()));
                    format!("{nombre} truncada en {}", x.len())
                }
                1 => {
                    for _ in 0..1 + a.hasta(40) {
                        let k = a.hasta(x.len());
                        x[k] = a.sig() as u8;
                    }
                    format!("{nombre} mutada {i}")
                }
                2 => {
                    // Cabeceras y tablas.
                    for _ in 0..1 + a.hasta(12) {
                        let k = meta + a.hasta((d.len() - meta).min(20_000));
                        x[k] = [0, 0xFF, 0x7F, 0x80, a.sig() as u8][a.hasta(5)];
                    }
                    format!("{nombre} metadatos {i}")
                }
                _ => {
                    // Un trozo copiado encima de otro.
                    let l = 1 + a.hasta(600);
                    let (o, k) = (a.hasta(d.len() - l), a.hasta(d.len() - l));
                    x.copy_within(o..o + l, k);
                    format!("{nombre} copiada {i}")
                }
            };
            probar(&x, &que, &mut peor);
            n += 1;
        }
    }
    for d in [&b""[..], b"MZ", &[0xFF; 4096], &[0; 70_000]] {
        probar(d, "sin forma", &mut peor);
        n += 1;
    }
    let _ = std::panic::take_hook();
    println!("{n} entradas hostiles, {} pánicos; la más lenta: {:.2?} ({})", PANICOS.load(Ordering::SeqCst), peor.0, peor.1);
    let w = DONDE.lock().unwrap();
    assert!(w.is_empty(), "{} fallos:\n{}", w.len(), w.iter().take(30).cloned().collect::<Vec<_>>().join("\n"));
    assert!(peor.0 < Duration::from_secs(20), "demasiado lenta: {peor:?}");
}
