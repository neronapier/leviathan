//! Entradas truncadas y mutadas: ni `panic`, ni bucles, ni memoria sin límite. Y salida siempre idéntica.
mod comun;
use comun::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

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

fn mutar(b: &[u8], semilla: u64) -> Vec<u8> {
    let mut a = Azar(semilla.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut v = b.to_vec();
    // La mitad conserva el tamaño: así el lector no la rechaza y la mutación llega al resto del motor.
    let (veces, clases) = if semilla % 2 == 0 { (1 + a.hasta(2), 3) } else { (1 + a.hasta(6), 7) };
    for _ in 0..veces {
        if v.is_empty() {
            break;
        }
        let p = a.hasta(v.len());
        match a.hasta(clases) {
            0 => v[p] ^= 1 << a.hasta(8),
            1 => v[p] = a.sig() as u8,
            2 => v[p] = [0, 1, 0x7f, 0x80, 0xff][a.hasta(5)],
            3 => (p..(p + 4).min(v.len())).for_each(|i| v[i] = 0xff),
            4 => v.truncate(p),
            5 => {
                let n = a.hasta(32).min(v.len() - p);
                let q = a.hasta(v.len() - n + 1);
                let t = v[p..p + n].to_vec();
                v[q..q + n].copy_from_slice(&t);
            }
            _ => {
                let n = a.hasta(9).min(v.len() - p);
                v.drain(p..p + n);
            }
        }
    }
    v
}

/// Las pruebas de este archivo van de una en una para no sumar sus hilos.
static TURNO: Mutex<()> = Mutex::new(());

/// Hilos de trabajo: fijos, se crean una vez y se reutilizan.
const HILOS: usize = 8;

/// Se detiene en el primer caso malo y lo guarda. Los `panic` se cuentan con el gancho global:
/// ni siquiera valen los que el programa contiene por dentro. Un caso sin fin lo corta el
/// límite de pasos del motor, y aquí cuenta como fallo.
fn probar(casos: Vec<(String, Vec<u8>)>) {
    static PANICOS: AtomicUsize = AtomicUsize::new(0);
    std::panic::set_hook(Box::new(|i| {
        PANICOS.fetch_add(1, Ordering::Relaxed);
        eprintln!("PANIC {i}");
    }));
    let ver = std::env::var_os("LEV_VER_RECHAZOS").is_some();
    let d = carpeta("en-curso");
    let (sig, utiles, peor) = (AtomicUsize::new(0), AtomicUsize::new(0), Mutex::new((Duration::ZERO, "")));
    let malo: Mutex<Option<String>> = Mutex::new(None);
    let vivos = AtomicUsize::new(HILOS);
    let actual: Vec<AtomicUsize> = (0..HILOS).map(|_| AtomicUsize::new(usize::MAX)).collect();
    std::thread::scope(|s| {
        // Último recurso si un caso escapa al límite de pasos: acaba todo el proceso y dice cuál era.
        s.spawn(|| {
            let mut quieto = vec![(usize::MAX, Instant::now()); HILOS];
            while vivos.load(Ordering::Relaxed) > 0 {
                std::thread::sleep(Duration::from_millis(200));
                for (h, q) in quieto.iter_mut().enumerate() {
                    let c = actual[h].load(Ordering::Relaxed);
                    if c != q.0 {
                        *q = (c, Instant::now());
                    } else if let (Some((n, b)), true) = (casos.get(c), q.1.elapsed() > Duration::from_secs(60)) {
                        let f = d.join("atascado.bin");
                        std::fs::write(&f, b).unwrap();
                        eprintln!("CASO SIN FIN {n}, guardado en {}", f.display());
                        std::process::exit(1);
                    }
                }
            }
        });
        for h in 0..HILOS {
            let (actual, vivos) = (&actual, &vivos);
            let (d, casos, sig, utiles, peor, malo) = (&d, &casos, &sig, &utiles, &peor, &malo);
            s.spawn(move || {
                // Cada motor tiene un solo hilo; este solo espera.
                let motor = lev_jvm::Motor::nuevo(1).unwrap();
                while malo.lock().unwrap().is_none() {
                    let c = sig.fetch_add(1, Ordering::Relaxed);
                    actual[h].store(c, Ordering::Relaxed);
                    let Some((n, b)) = casos.get(c) else { break };
                    let (t, antes) = (Instant::now(), PANICOS.load(Ordering::Relaxed));
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| motor.decompilar(b)));
                    let t = t.elapsed();
                    let mut mal = None;
                    if r.is_err() || PANICOS.load(Ordering::Relaxed) != antes {
                        mal = Some("panic (en este caso o en uno simultáneo)".to_string());
                    }
                    if t > Duration::from_secs(20) {
                        mal = Some(format!("tardó {t:?}"));
                    }
                    if let (Ok(Err(x)), true) = (&r, ver) {
                        eprintln!("RECHAZO {x}");
                    }
                    if let Ok(Ok(s)) = &r {
                        utiles.fetch_add(1, Ordering::Relaxed);
                        if let Some(x) = s.notas.iter().find(|x| x.contains("límite de pasos")) {
                            mal = Some(x.clone());
                        }
                        let segura = |r: &str| !r.starts_with('/') && !r.contains('\\') && !r.split('/').any(|p| p.is_empty() || p == "..");
                        if let Some(a) = s.archivos.iter().find(|a| !segura(&a.ruta)) {
                            mal = Some(format!("ruta insegura {:?}", a.ruta));
                        }
                    }
                    {
                        let mut p = peor.lock().unwrap();
                        if t > p.0 {
                            *p = (t, n);
                        }
                    }
                    if let Some(m) = mal {
                        let f = d.join(format!("malo-{h}.bin"));
                        std::fs::write(&f, b).unwrap();
                        malo.lock().unwrap().get_or_insert(format!("{n}: {m}\n  guardado en {}", f.display()));
                    }
                }
                actual[h].store(usize::MAX, Ordering::Relaxed);
                vivos.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });
    let _ = std::panic::take_hook();
    let (t, n) = peor.into_inner().unwrap();
    println!("{} de {} entradas ({} con salida), {} panic, la más lenta {} ms ({n})", sig.into_inner().min(casos.len()), casos.len(), utiles.into_inner(), PANICOS.load(Ordering::Relaxed), t.as_millis());
    if let Some(m) = malo.into_inner().unwrap() {
        panic!("{m}");
    }
}

#[test]
fn mutadas_y_truncadas() {
    let _turno = TURNO.lock().unwrap_or_else(|e| e.into_inner());
    // Entradas que en su día se atascaron: clases anónimas que se crean a sí mismas.
    let viejas = archivos(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/muestras"), "bin");
    let mut base: Vec<(String, Vec<u8>)> = vec![("AndroidManifest".into(), zip(&[("AndroidManifest.xml".into(), manifiesto())]))];
    if hay(&jdk("javac")) {
        let raiz = carpeta("hostiles");
        for p in PROGRAMAS {
            let d = raiz.join(p);
            javac(&["-g"], &d, &[programa(p)]).unwrap();
            base.push((format!("{p}.jar"), jar_de(&d)));
            for f in archivos(&d, "class") {
                base.push((f.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read(f).unwrap()));
            }
            if hay(&d8()) {
                base.push((format!("{p}.dex"), dex_de(&d, &d.join("dex"), "35", "--release").unwrap()));
            }
        }
    }
    let por_caso = std::env::var("LEV_MUTACIONES").ok().and_then(|v| v.parse().ok()).unwrap_or(400u64);
    let mut casos: Vec<(String, Vec<u8>)> = viejas.iter().map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read(p).unwrap())).collect();
    assert!(casos.len() >= 2);
    for (i, (n, b)) in base.iter().enumerate() {
        // Los DEX concentran todo un programa en un archivo: más mutaciones.
        let k = if n.ends_with(".dex") || n == "AndroidManifest" { por_caso * 5 } else { por_caso };
        for s in 0..k {
            casos.push((format!("{n}#{s}"), mutar(b, s + 1 + i as u64 * 1_000_003)));
        }
        for t in 0..60 {
            casos.push((format!("{n}[..{t}/60]"), b[..b.len() * t / 60].to_vec()));
        }
    }
    // Dentro de un APK comprimido casi toda mutación rompe el ZIP: el manifiesto se muta antes de empaquetar.
    for s in 0..por_caso * 10 {
        casos.push((format!("axml#{s}"), zip(&[("AndroidManifest.xml".into(), mutar(&manifiesto(), s + 77))])));
    }
    // Repetir un caso concreto: LEV_CASO='Clases.dex#245'.
    if let Ok(n) = std::env::var("LEV_CASO") {
        casos.retain(|c| c.0 == n);
        if let Some(c) = casos.first() {
            std::fs::write(carpeta("caso").join("caso.bin"), &c.1).unwrap();
        }
    }
    probar(casos);
}

/// Manifiesto binario mínimo hecho a mano.
fn manifiesto() -> Vec<u8> {
    axml_ejemplo(false)
}

#[test]
fn manifiesto_decodificado() {
    for utf8 in [false, true] {
        let s = lev_jvm::decompilar(&zip(&[("AndroidManifest.xml".into(), axml_ejemplo(utf8))])).unwrap();
        let t = &s.archivos.iter().find(|a| a.ruta == "AndroidManifest.xml").unwrap().texto;
        assert_eq!(
            t,
            r#"<?xml version="1.0" encoding="utf-8"?>
<manifest
    xmlns:android="http://schemas.android.com/apk/res/android"
    package="pe.ejemplo.notas"
    android:versionCode="7">
    <application
        android:label="Notas &amp; más"
        android:debuggable="true"
        android:theme="@0x7f010002" />
</manifest>
"#
        );
    }
}

fn axml_ejemplo(utf8: bool) -> Vec<u8> {
    // Las tres primeras van con identificador; la tercera sin nombre, como tras un ofuscador.
    let cadenas = ["versionCode", "label", "", "theme", "android", "http://schemas.android.com/apk/res/android", "manifest", "package", "pe.ejemplo.notas", "application", "Notas & más"];
    let ids = [0x0101021bu32, 0x01010001, 0x0101000f, 0x01010000];
    let no = u32::MAX;
    let bloque = |tipo: u16, cab: &[u32], resto: &[u8]| {
        let mut v = vec![];
        v.extend(tipo.to_le_bytes());
        v.extend((8 + cab.len() as u16 * 4).to_le_bytes());
        v.extend((8 + cab.len() as u32 * 4 + resto.len() as u32).to_le_bytes());
        cab.iter().for_each(|c| v.extend(c.to_le_bytes()));
        v.extend(resto);
        v
    };
    let pal = |v: &[u32]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let (mut ind, mut dat) = (vec![], vec![]);
    for c in cadenas {
        ind.push(dat.len() as u32);
        if utf8 {
            dat.extend([c.encode_utf16().count() as u8, c.len() as u8]);
            dat.extend(c.as_bytes());
            dat.push(0);
        } else {
            dat.extend((c.encode_utf16().count() as u16).to_le_bytes());
            c.encode_utf16().chain([0]).for_each(|u| dat.extend(u.to_le_bytes()));
        }
    }
    dat.resize(dat.len().next_multiple_of(4), 0);
    let mut cuerpo = pal(&ind);
    let inicio = 28 + cuerpo.len() as u32;
    cuerpo.extend(dat);
    let mut v = bloque(1, &[cadenas.len() as u32, 0, if utf8 { 0x100 } else { 0 }, inicio, 0], &cuerpo);
    v.extend(bloque(0x180, &[], &pal(&ids)));
    let elemento = |nombre: u32, at: &[[u32; 5]]| {
        let mut r = pal(&[no, nombre, 20 | 20 << 16, at.len() as u32, 0]);
        at.iter().for_each(|a| r.extend(pal(&[a[0], a[1], a[2], 8 | a[3] << 24, a[4]])));
        bloque(0x102, &[1, no], &r)
    };
    v.extend(bloque(0x100, &[1, no], &pal(&[4, 5])));
    v.extend(elemento(6, &[[no, 7, 8, 3, 8], [5, 0, no, 0x10, 7]]));
    v.extend(elemento(9, &[[5, 1, 10, 3, 10], [5, 2, no, 0x12, no], [5, 3, no, 1, 0x7f010002]]));
    v.extend(bloque(0x103, &[1, no], &pal(&[no, 9])));
    v.extend(bloque(0x103, &[1, no], &pal(&[no, 6])));
    v.extend(bloque(0x101, &[1, no], &pal(&[4, 5])));
    bloque(3, &[], &v)
}

/// Mismo resultado byte a byte con cualquier número de hilos.
#[test]
fn determinista() {
    let _turno = TURNO.lock().unwrap_or_else(|e| e.into_inner());
    if !hay(&jdk("javac")) || !hay(&d8()) {
        return;
    }
    let d = carpeta("determinista");
    for p in PROGRAMAS {
        javac(&[], &d.join("c"), &[programa(p)]).unwrap();
    }
    let mut entradas = vec![jar_de(&d.join("c")), dex_de(&d.join("c"), &d.join("d"), "26", "--release").unwrap()];
    entradas.extend(archivos(&herramientas().join("ghidra"), "jar").into_iter().filter(|p| p.ends_with("SoftwareModeling.jar")).map(|p| std::fs::read(p).unwrap()));
    for b in entradas {
        let con = |n: usize| {
            let s = lev_jvm::Motor::nuevo(n).unwrap().decompilar(&b).unwrap();
            (s.archivos.into_iter().map(|a| (a.ruta, a.texto)).collect::<Vec<_>>(), s.notas)
        };
        let uno = con(1);
        assert!(!uno.0.is_empty());
        for n in [2, 5, 8] {
            assert!(con(n) == uno, "cambia con {n} hilos");
        }
    }
}

/// La función pública se puede llamar desde los hilos de otro grupo de rayon sin acumular hilos ni pila.
#[test]
fn llamadas_simultaneas() {
    use rayon::prelude::*;
    let _turno = TURNO.lock().unwrap_or_else(|e| e.into_inner());
    if !hay(&jdk("javac")) {
        return;
    }
    let d = carpeta("simultaneas");
    for p in PROGRAMAS {
        javac(&[], &d, &[programa(p)]).unwrap();
    }
    let jar = jar_de(&d);
    let de = |s: lev_comun::Salida| s.archivos.into_iter().map(|a| (a.ruta, a.texto)).collect::<Vec<_>>();
    let uno = de(lev_jvm::decompilar(&jar).unwrap());
    let grupo = rayon::ThreadPoolBuilder::new().num_threads(HILOS).build().unwrap();
    let iguales = grupo.install(|| (0..400).into_par_iter().filter(|_| de(lev_jvm::decompilar(&jar).unwrap()) == uno).count());
    assert_eq!(iguales, 400);
}
