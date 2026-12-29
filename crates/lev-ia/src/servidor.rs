//! El `llama-server` que lleva el modelo: uno que se arranca aquí y se cierra al acabar, o uno que ya está abierto.
use crate::http::{Cliente, Direccion, Hilo};
use crate::protocolo::{Avance, Clase, Hueco, Peticion, Relleno, Respuesta, Vistazo};
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Map, Value};
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// Trozos de palabra que caben entre pregunta y respuesta: de sobra para una función, y ocupan poco.
const CONTEXTO: u32 = 16384;
/// Lo que se deja libre en la tarjeta para los demás programas, en MiB.
const MARGEN: u64 = 2048;
/// Lo que `--fit` no cuenta y acaba ocupando: sin sumarlo, medido, quedaban libres 1420 MiB de los 2048.
const SIN_CONTAR: u64 = 768;
/// Lo que ocupa el modelo además de sus pesos, en MiB.
const TRABAJO: u64 = 1536;
/// Si este proceso muriera sin poder cerrarlo, el servidor suelta solo la memoria.
const SIN_USO: u32 = 180;
const CARGA: Duration = Duration::from_secs(290);
/// Lo que puede estar sin decir nada mientras lee o piensa: en el procesador, un trozo largo tarda.
const CALLADO: Duration = Duration::from_secs(300);
/// Cada cuánto se dice cómo va.
const RITMO: Duration = Duration::from_millis(400);

/// Con qué servidor se habla.
#[derive(Clone, Debug)]
pub enum Cual {
    Propio { programa: PathBuf, modelo: PathBuf, cpu: bool },
    Abierto { en: Direccion, nombre: Option<String> },
}
/// Al soltarlo se cierra.
struct Hijo(Child);
impl Drop for Hijo {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
pub struct Servidor {
    http: Cliente,
    _hijo: Option<Hijo>,
    nombre: String,
    pub modelo: String,
    pub donde: String,
    pub lento: bool,
}

fn programa(p: &Path) -> Command {
    let mut c = Command::new(p);
    // Lo que tenga puesto el usuario para los suyos no es para este.
    for (k, _) in std::env::vars_os() { if k.to_string_lossy().starts_with("LLAMA_") || k == "LEVIATHAN_CLAVE" { c.env_remove(k); } }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        c.creation_flags(0x0800_0000);
    }
    c
}
/// Una tarjeta: nombre y MiB libres.
type Tarjeta = (String, u64);
/// `  CUDA0: NVIDIA GeForce RTX 5090 (32148 MiB, 29973 MiB free)`
fn tarjetas(t: &str) -> Vec<Tarjeta> {
    t.lines().filter_map(|l| {
        let (_, r) = l.trim().split_once(": ")?;
        let (n, m) = r.rsplit_once(" (")?;
        Some((n.to_string(), m.strip_suffix(" MiB free)")?.rsplit_once(' ')?.1.parse().ok()?))
    }).collect()
}
/// La memoria que se puede usar, en MiB, donde se puede saber.
fn memoria() -> Option<u64> {
    let t = std::fs::read_to_string("/proc/meminfo").ok()?;
    t.lines().find_map(|l| l.strip_prefix("MemAvailable:"))?.trim().trim_end_matches(" kB").parse::<u64>().ok().map(|k| k / 1024)
}
/// Dónde va a ir un modelo de ese tamaño, o por qué no cabe. Todo en MiB.
fn repartir(pesos: u64, libres: &[Tarjeta], memoria: Option<u64>, cpu: bool) -> Result<Vistazo> {
    let gb = |m: u64| format!("{:.1} GB", m as f64 * 1.048576 / 1000.0).replace('.', ",");
    let hace_falta = pesos + TRABAJO;
    let tarjeta: u64 = if cpu { 0 } else { libres.iter().map(|t| t.1.saturating_sub(MARGEN)).sum() };
    let nombres = libres.iter().map(|t| &t.0[..]).collect::<Vec<_>>().join(" y ");
    if tarjeta >= hace_falta { return Ok(Vistazo { donde: nombres, ..Default::default() }) }
    if let Some(m) = memoria && m + tarjeta < hace_falta + MARGEN {
        let hay = libres.iter().map(|t| t.1).sum::<u64>();
        bail!("no cabe: el modelo necesita {} y hay libres {} de memoria{}. Cierra otros programas o elige un modelo más pequeño", gb(hace_falta), gb(m), if cpu || libres.is_empty() { String::new() } else { format!(" y {} en la tarjeta", gb(hay)) })
    }
    let libre = gb(libres.iter().map(|t| t.1).sum());
    // Con un resto pequeño no compensa ir y venir de la tarjeta.
    let sin = tarjeta < hace_falta / 10;
    let porque = if cpu { "irá entero en el procesador".into() }
        else if libres.is_empty() { "no hay una tarjeta gráfica que llama-server pueda usar, y el modelo irá en el procesador".into() }
        else { format!("en la tarjeta gráfica quedan libres {libre} y el modelo necesita {}: {} irá al procesador", gb(hace_falta + MARGEN), if sin { "todo" } else { "una parte" }) };
    Ok(Vistazo { donde: if sin { "procesador".into() } else { format!("{nombres} y procesador, más lento: en la tarjeta quedan libres {libre}") }, lento: true, porque })
}
/// Dónde iría ese modelo ahora.
fn sitio(p: &Path, modelo: &Path, cpu: bool) -> Result<Vistazo> {
    let pesos = std::fs::metadata(modelo).with_context(|| format!("no se puede leer {}", modelo.display()))?.len() >> 20;
    let o = programa(p).arg("--list-devices").stdin(Stdio::null()).output().with_context(|| format!("no se pudo arrancar {}", p.display()))?;
    let t = String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr);
    ensure!(o.status.success() && t.contains("Available devices"), "{} no es un llama-server que sirva: no dice qué tarjetas hay", p.display());
    repartir(pesos, &tarjetas(&t), memoria(), cpu)
}
pub fn mirar(c: &Cual) -> Result<Vistazo> {
    match c {
        Cual::Propio { programa, modelo, cpu } => sitio(programa, modelo, *cpu),
        Cual::Abierto { en, .. } => Ok(Vistazo { donde: en.to_string(), ..Default::default() }),
    }
}

fn json_de(b: &[u8]) -> Value { serde_json::from_slice(b).unwrap_or_default() }
/// Lo que explica de un error.
fn motivo(codigo: u16, b: &[u8]) -> String {
    let v = json_de(b);
    let t = v["error"]["message"].as_str().or(v["error"].as_str()).unwrap_or_default();
    match codigo {
        401 | 403 => "el servidor pide una clave: usa uno propio".into(),
        _ if t.is_empty() => format!("el servidor del modelo contesta con el error {codigo}"),
        _ => format!("el servidor del modelo dice: {}", t.chars().take(300).collect::<String>()),
    }
}

/// La forma de la respuesta, en el orden en que se pregunta, y lo que puede ocupar.
fn esquema(v: &[Hueco]) -> (Value, u32) {
    let mut m = Map::new();
    let mut tope = 100;
    for h in v {
        let texto = |n: u32| json!({ "type": "string", "maxLength": n });
        let x = if h.clase == Clase::Texto { texto(240) } else { json!({ "type": "string", "pattern": "^[a-zA-Z_][a-zA-Z0-9_]{0,47}$" }) };
        tope += if h.clase == Clase::Texto { 120 } else { 48 };
        let x = if h.motivo { tope += 60; json!({ "type": "object", "properties": { "name": x, "why": texto(120) }, "required": ["name", "why"], "additionalProperties": false }) } else { x };
        m.insert(h.clave.clone(), x);
    }
    let claves: Vec<Value> = m.keys().map(|k| k.as_str().into()).collect();
    (json!({ "type": "object", "properties": m, "required": claves, "additionalProperties": false }), tope)
}
fn rellenos(v: &[Hueco], r: &Value) -> Option<Vec<Relleno>> {
    v.iter().map(|h| {
        let x = r.get(&h.clave)?;
        Some(if h.motivo { Relleno { texto: x["name"].as_str()?.into(), motivo: x["why"].as_str()?.into() } } else { Relleno { texto: x.as_str()?.into(), motivo: String::new() } })
    }).collect()
}

impl Servidor {
    pub fn abrir(c: &Cual, hilo: Hilo, fin: &AtomicBool) -> Result<Self> {
        match c {
            Cual::Propio { programa, modelo, cpu } => Self::arrancar(programa, modelo, *cpu, hilo, fin),
            Cual::Abierto { en, nombre } => Self::usar(*en, nombre.as_deref(), hilo),
        }
    }
    fn arrancar(p: &Path, modelo: &Path, cpu: bool, hilo: Hilo, fin: &AtomicBool) -> Result<Self> {
        let v = sitio(p, modelo, cpu)?;
        let no = || format!("no se pudo arrancar {}", p.display());
        // El sistema da un puerto libre. Si otro lo cogiera antes, el servidor no arrancaría, y se vería.
        let puerto = std::net::TcpListener::bind("127.0.0.1:0")?.local_addr()?.port();
        // Sin clave, cualquier página abierta en el navegador podría usarlo.
        let azar = || std::hash::BuildHasher::hash_one(&std::collections::hash_map::RandomState::new(), Instant::now());
        let clave = format!("{:016x}{:016x}", azar(), azar());
        let mut c = programa(p);
        c.env("LLAMA_API_KEY", &clave).arg("--model").arg(modelo)
            .args(["--host", "127.0.0.1", "--port", &puerto.to_string(), "--ctx-size", &CONTEXTO.to_string(), "--parallel", "1", "--jinja", "--no-webui", "--offline", "--cache-ram", "0", "--sleep-idle-seconds", &SIN_USO.to_string()]);
        // Pone en la tarjeta lo que quepa dejando el margen, y el resto en el procesador.
        // Lee por tandas y solo dice cómo va al acabar cada una: con las de siempre, de 2048, puede callar varios minutos.
        if v.lento { c.args(["--batch-size", "512"]); }
        if cpu || v.donde == "procesador" { c.args(["--device", "none"]); } else { c.args(["--fit", "on", "--fit-target", &(MARGEN + SIN_CONTAR).to_string()]); }
        let mut h = Hijo(c.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().with_context(no)?);
        let quejas = Arc::new(Mutex::new(String::new()));
        if let Some(e) = h.0.stderr.take() {
            let q = quejas.clone();
            std::thread::spawn(move || {
                let mut e = BufReader::new(e);
                let mut l = vec![];
                while e.by_ref().take(1 << 16).read_until(b'\n', &mut l).is_ok_and(|n| n > 0) {
                    let t = String::from_utf8_lossy(&l);
                    if [" E ", "error", "failed"].iter().any(|x| t.contains(x)) { *q.lock().unwrap_or_else(|e| e.into_inner()) = t.trim().chars().take(300).collect() }
                    l.clear();
                }
            });
        }
        let http = Cliente { en: Direccion::propia(puerto), clave, hilo };
        let ini = Instant::now();
        loop {
            ensure!(!fin.load(Relaxed), "cancelado");
            if let Some(s) = h.0.try_wait()? {
                std::thread::sleep(Duration::from_millis(50));
                let q = quejas.lock().unwrap_or_else(|e| e.into_inner()).clone();
                bail!("llama-server se ha cerrado al cargar el modelo ({s}){}", if q.is_empty() { String::new() } else { format!(": {q}") })
            }
            if matches!(http.pedir("GET", "/health", b"", Duration::from_secs(5)), Ok((200, _))) { break }
            ensure!(ini.elapsed() < CARGA, "el modelo no ha terminado de cargar en {} s", CARGA.as_secs());
            std::thread::sleep(Duration::from_millis(200));
        }
        Ok(Self { http, _hijo: Some(h), nombre: String::new(), modelo: modelo.file_stem().unwrap_or_default().to_string_lossy().into_owned(), donde: v.donde, lento: v.lento })
    }
    /// El de otro: ni se cierra ni se le hace cargar nada, que descargaría lo que esté usando otro programa.
    fn usar(en: Direccion, nombre: Option<&str>, hilo: Hilo) -> Result<Self> {
        let http = Cliente { en, clave: String::new(), hilo };
        let (n, b) = http.pedir("GET", "/v1/models", b"", Duration::from_secs(10))?;
        ensure!(n == 200, "{}", motivo(n, &b));
        let v = json_de(&b);
        let hay: Vec<(&str, bool)> = v["data"].as_array().into_iter().flatten().filter_map(|m| Some((m["id"].as_str()?, m["status"]["value"].as_str().is_none_or(|s| s == "loaded")))).collect();
        ensure!(!hay.is_empty(), "el servidor de {en} no dice qué modelos tiene");
        let lista = || hay.iter().take(20).map(|m| m.0).collect::<Vec<_>>().join(", ");
        let (id, cargado) = match nombre {
            Some(x) => *hay.iter().find(|m| m.0 == x).with_context(|| format!("el servidor de {en} no tiene {x}. Tiene: {}", lista()))?,
            None => {
                let v: Vec<_> = hay.iter().filter(|m| m.1).collect();
                match v[..] { [m] => *m, [] => (hay[0].0, false), _ => bail!("el servidor de {en} tiene varios modelos: di cuál. Tiene: {}", lista()) }
            }
        };
        ensure!(cargado, "el servidor de {en} no tiene cargado {id}, y cargarlo podría descargar el que use otro programa. Cárgalo tú, o arranca uno propio");
        // Sin nombre puesto, el servidor da la ruta del archivo.
        let corto = id.strip_suffix(".gguf").map_or(id, |t| t.rsplit(['/', '\\']).next().unwrap_or(id));
        Ok(Self { http, _hijo: None, nombre: id.into(), modelo: corto.into(), donde: en.to_string(), lento: false })
    }

    /// Dice cómo va mientras contesta.
    pub fn preguntar(&self, p: &Peticion, di: &mut dyn FnMut(Avance)) -> Result<Respuesta> {
        let (esquema, tope) = esquema(&p.huecos);
        let mut b = json!({
            "messages": [{ "role": "system", "content": p.sistema }, { "role": "user", "content": p.texto }],
            "response_format": { "type": "json_schema", "json_schema": { "name": "respuesta", "strict": true, "schema": esquema } },
            "max_tokens": tope.saturating_add(p.pensar), "temperature": p.temperatura, "seed": 0, "cache_prompt": false,
            "stream": true, "stream_options": { "include_usage": true }, "return_progress": true,
        });
        if !self.nombre.is_empty() { b["model"] = self.nombre.as_str().into() }
        if !p.esfuerzo.is_empty() { b["reasoning_effort"] = p.esfuerzo.as_str().into() }
        if p.pensar > 0 { b["reasoning_budget_tokens"] = p.pensar.into() }
        // Lo cargó otro y puede haberlo descargado: que no lo vuelva a cargar por esto.
        let ruta = if self._hijo.is_some() { "/v1/chat/completions" } else { "/v1/chat/completions?autoload=false" };
        let (mut texto, mut fin, mut mal, mut uso, mut a, mut dicho) = (String::new(), String::new(), None, Value::Null, Avance::default(), Instant::now());
        let r = self.http.lineas("POST", ruta, &serde_json::to_vec(&b)?, CALLADO, &mut |l| {
            let Some(l) = l.strip_prefix(b"data: ") else { return l.trim_ascii().is_empty() || l.starts_with(b":") };
            if l.trim_ascii() == b"[DONE]" { return true }
            let v = json_de(l);
            if v["error"].is_object() { mal = Some(motivo(v["error"]["code"].as_u64().map_or(500, |c| c.min(999) as u16), l)) }
            if v["usage"].is_object() { uso = v["usage"].clone() }
            if let (Some(k), Some(t)) = (v["prompt_progress"]["processed"].as_f64(), v["prompt_progress"]["total"].as_f64().filter(|t| *t > 0.0)) { a.leido = (k / t).clamp(0.0, 1.0) as f32 }
            let c = &v["choices"][0];
            let d = &c["delta"];
            if let Some(t) = d["content"].as_str().filter(|t| !t.is_empty()) { texto.push_str(t); a.escritos += 1 }
            if d["reasoning_content"].as_str().is_some_and(|t| !t.is_empty()) { a.escritos += 1 }
            if a.escritos > 0 { a.leido = 1.0 }
            if let Some(t) = c["finish_reason"].as_str() { fin = t.into() }
            if dicho.elapsed() >= RITMO { dicho = Instant::now(); di(a) }
            true
        });
        // Si falla a mitad lo dice y corta: importa lo que ha dicho.
        if let Some(m) = mal { bail!(m) }
        let (n, r) = r?;
        ensure!(n == 200, "{}", motivo(n, &r));
        let huecos = serde_json::from_str::<Value>(&texto).ok().and_then(|r| rellenos(&p.huecos, &r)).context(if fin == "length" { "se ha quedado sin sitio para contestar" } else { "no ha contestado con la forma que se le pide" })?;
        Ok(Respuesta { id: p.id, huecos, error: None, leidos: uso["prompt_tokens"].as_u64().unwrap_or(0), escritos: uso["completion_tokens"].as_u64().unwrap_or(0) })
    }
    /// ¿Sigue ahí? Si no, no vale la pena seguir preguntando.
    pub fn vive(&self) -> bool { matches!(self.http.pedir("GET", "/health", b"", Duration::from_secs(10)), Ok((200, _))) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn la_forma_sigue_el_orden_de_la_pregunta() {
        let h = |clave: &str, clase, motivo| Hueco { clave: clave.into(), clase, motivo };
        let v = [h("summary", Clase::Texto, false), h("fun_1", Clase::Nombre, true), h("a.b", Clase::Nombre, false)];
        assert_eq!(esquema(&v).0["required"], json!(["summary", "fun_1", "a.b"]));
        assert_eq!(esquema(&v).0["properties"].as_object().unwrap().keys().collect::<Vec<_>>(), ["summary", "fun_1", "a.b"]);
        let r = json!({ "a.b": "x", "fun_1": { "name": "n", "why": "w" }, "summary": "s", "otra": 1 });
        assert_eq!(rellenos(&v, &r).unwrap().iter().map(|x| &x.texto[..]).collect::<Vec<_>>(), ["s", "n", "x"]);
        for r in [json!({}), json!([]), json!({ "a.b": 3, "fun_1": { "name": "n", "why": "w" }, "summary": "s" }), json!({ "a.b": "x", "fun_1": "n", "summary": "s" })] { assert_eq!(rellenos(&v, &r), None, "{r}") }
    }
    #[test]
    fn se_lee_lo_que_hay_libre() {
        let t = "ggml_cuda_init: algo\nAvailable devices:\n  CUDA0: NVIDIA GeForce RTX 5090 (32148 MiB, 29973 MiB free)\n  Vulkan1: Otra (x) (100 MiB, 7 MiB free)\n  raro: (";
        assert_eq!(tarjetas(t), [("NVIDIA GeForce RTX 5090".to_string(), 29973), ("Otra (x)".to_string(), 7)]);
        assert!(tarjetas("Available devices:\n").is_empty());
    }
    #[test]
    fn si_no_cabe_se_dice_y_si_cabe_en_parte_tambien() {
        let t = |libre| [("Una".to_string(), libre)];
        assert_eq!(repartir(19000, &t(30000), Some(30000), false).unwrap().donde, "Una");
        assert!(repartir(19000, &t(15000), Some(30000), false).unwrap().donde.starts_with("Una y procesador, más lento"));
        assert_eq!(repartir(19000, &t(2500), Some(30000), false).unwrap().donde, "procesador");
        assert_eq!(repartir(19000, &t(30000), Some(30000), true).unwrap().donde, "procesador");
        assert_eq!(repartir(19000, &[], None, false).unwrap().donde, "procesador");
        let v = repartir(19000, &t(15000), Some(30000), false).unwrap();
        assert!(v.lento && v.porque == "en la tarjeta gráfica quedan libres 15,7 GB y el modelo necesita 23,7 GB: una parte irá al procesador", "{v:?}");
        assert!(!repartir(19000, &t(30000), Some(30000), false).unwrap().lento);
        let e = repartir(19000, &t(3000), Some(8000), false).unwrap_err().to_string();
        assert!(e.starts_with("no cabe: el modelo necesita 21,5 GB y hay libres 8,4 GB de memoria y 3,1 GB en la tarjeta"), "{e}");
        assert!(repartir(19000, &t(30000), Some(8000), true).is_err());
    }
}
