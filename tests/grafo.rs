//! El grafo frente a programas de los que se conoce la verdad: se compilan aquí y solo se analizan. Hacen falta `gcc` y,
//! para la frontera con Java, `javac`.
use lev_comun::grafo::{exportar, Certeza, Clase, Formato, Grafo, Relacion};
use leviathan::consultar::{consultar, Pregunta};
use leviathan::persistencia::{self, Abierto};
use leviathan::verificar::Opciones;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

fn op() -> Opciones {
    Opciones { entradas: 30, demostrar: false, ..Default::default() }
}
fn abrir(ruta: &Path, salida: &Path) -> Abierto {
    persistencia::abrir(ruta, salida, &op(), false, &Default::default()).unwrap()
}
fn corre(c: &mut Command) {
    let s = c.output().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    assert!(s.status.success(), "{c:?}\n{}", String::from_utf8_lossy(&s.stderr));
}
fn fuente(n: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(n)
}
/// Símbolos del binario sin tocar: dirección -> nombre.
fn simbolos(p: &Path) -> BTreeMap<u64, String> {
    let b = std::fs::read(p).unwrap();
    let e = goblin::elf::Elf::parse(&b).unwrap();
    e.syms.iter().filter(|s| s.st_value != 0 && (s.is_function() || s.st_type() == goblin::elf::sym::STT_OBJECT)).filter_map(|s| Some((s.st_value, e.strtab.get_at(s.st_name)?.to_string()))).collect()
}

const FUNCIONES: [&str; 11] = ["nueva", "importe", "rebajar", "sumar", "por_codigo", "profundo", "doble", "triple", "aplicar", "informar", "main"];
/// La verdad, leída en `ventas.c`: función, relación y destino. `+18` es el campo que hay en ese desplazamiento de `venta`.
const VERDAD: &str = "
nueva llama malloc exit | escribe +0 +8 +c +10 +18 +20 abiertas | lee abiertas
importe lee +8 +10 tarifa
rebajar escribe +c | lee escalones
sumar lee +0 +8 +18 | escribe total_codigos
profundo llama profundo
doble lee abiertas
triple lee abiertas
aplicar lee operaciones
informar llama importe sumar
main llama nueva rebajar informar qsort profundo aplicar | escribe +18 | cita por_codigo
operaciones cita doble triple";
const TEXTOS: [(&str, &str); 4] = [("nueva", "sin memoria para la venta"), ("informar", "importe de la venta"), ("informar", "codigos sumados"), ("main", "orden final")];

fn verdad() -> BTreeSet<(String, String, String)> {
    VERDAD.lines().filter(|l| !l.is_empty()).flat_map(|l| {
        let (f, r) = l.split_once(' ').unwrap();
        r.split(" | ").flat_map(move |p| { let mut v = p.split(' '); let que = v.next().unwrap(); v.map(move |x| (f.to_string(), que.to_string(), x.to_string())) })
    }).collect()
}
/// Lo mismo, según el grafo, con los nombres de los símbolos aunque el programa ya no los lleve.
fn hallado(g: &Grafo, s: &BTreeMap<u64, String>) -> BTreeSet<(String, String, String)> {
    let nombre = |n: u32| {
        let x = &g.nodos[n as usize];
        match (x.clase, x.dir()) {
            (Clase::Campo, _) => {
                let d = u64::from_str_radix(x.id.rsplit('+').next().unwrap(), 16).unwrap();
                // Un texto se copia a trozos: todos son el campo `cliente`.
                format!("+{:x}", if (0x20..0x38).contains(&d) { 0x20 } else { d })
            }
            (Clase::Funcion | Clase::Dato, Some(d)) => s.get(&d).cloned().unwrap_or_else(|| x.id.clone()),
            _ => x.nombre.clone(),
        }
    };
    g.aristas.iter().filter(|a| matches!(a.que, Relacion::Llama | Relacion::Lee | Relacion::Escribe | Relacion::Cita)).map(|a| (nombre(a.de), a.que.clave().to_string(), nombre(a.a))).filter(|x| FUNCIONES.contains(&&x.0[..]) || x.0 == "operaciones").collect()
}

#[test]
fn el_grafo_nativo_dice_la_verdad() {
    let t = tempfile::tempdir().unwrap();
    let v = verdad();
    for opt in ["-O0", "-O1", "-O2"] {
        let con = t.path().join(format!("ventas{opt}"));
        corre(Command::new("gcc").args([opt, "-w", "-o"]).arg(&con).arg(fuente("grafo/ventas.c")));
        let s = simbolos(&con);
        let sin = t.path().join(format!("ventas{opt}_sin"));
        corre(Command::new("strip").arg("-o").arg(&sin).arg(&con));
        for p in [&con, &sin] {
            let a = abrir(p, &p.with_extension("salida"));
            let g = a.grafo().unwrap();
            let mut h = hallado(g, &s);
            // Un salto por una tabla constante se resuelve entero: en vez de leer la tabla, llama a lo que hay en ella.
            let tabla = |x: &str| ("aplicar".to_string(), "llama".to_string(), x.to_string());
            if h.remove(&tabla("doble")) & h.remove(&tabla("triple")) {
                h.extend(v.iter().filter(|x| x.0 == "operaciones" || x.2 == "operaciones").cloned());
            }
            let que = p.file_name().unwrap().to_string_lossy();
            let faltan: Vec<_> = v.difference(&h).collect();
            assert!(faltan.is_empty(), "{que}: faltan {faltan:?}\nhay {h:#?}");
            // Lo demás, solo textos y lo que el compilador pone en lugar de lo escrito.
            let sobran: Vec<_> = h.difference(&v).filter(|x| x.1 != "cita" && !["puts", "printf", "strcpy", "__printf_chk", "__strcpy_chk"].contains(&&x.2[..])).collect();
            assert!(sobran.is_empty(), "{que}: sobran {sobran:?}");
            for (f, t) in TEXTOS {
                assert!(h.iter().any(|x| x.0 == f && x.1 == "cita" && x.2.starts_with(t)), "{que}: {f} no cita «{t}»: {h:#?}");
                assert_eq!(h.iter().filter(|x| x.2.starts_with(t)).count(), 1, "{que}: «{t}» lo cita alguien más");
            }
            // Lo que solo se sabe por los accesos o por un puntero en los datos no se da por seguro.
            for a in g.aristas.iter().filter(|a| g.nodos[a.de as usize].clase != Clase::Programa) {
                let c = [a.de, a.a].map(|n| g.nodos[n as usize].clase);
                if c.contains(&Clase::Campo) || c.contains(&Clase::Tipo) || c[0] == Clase::Dato { assert_eq!(a.certeza, Certeza::Deducida, "{que}: {a:?}") }
                if a.que == Relacion::Llama { assert_eq!(a.certeza, Certeza::Segura) }
            }
        }
    }
}

#[test]
fn java_y_su_biblioteca_se_enlazan() {
    // Las herramientas de fuera se buscan igual que en `lev-jvm`.
    let jdk = std::env::var_os("LEV_HERRAMIENTAS").map(PathBuf::from).map(|h| h.join("jdk/bin/javac")).filter(|p| p.exists());
    let Some(javac) = jdk.or_else(|| Command::new("javac").arg("-version").output().is_ok().then(|| "javac".into())) else { return eprintln!("sin javac: no se prueba la frontera con Java") };
    let t = tempfile::tempdir().unwrap();
    let d = t.path().join("app");
    std::fs::create_dir(&d).unwrap();
    corre(Command::new(&javac).args(["-encoding", "UTF-8", "--release", "8", "-Xlint:-options", "-d"]).arg(&d).arg(fuente("grafo/Puente.java")));
    corre(Command::new("gcc").args(["-O2", "-w", "-s", "-shared", "-fPIC", "-o"]).arg(d.join("libpuente.so")).arg(fuente("grafo/puente.c")));
    let a = abrir(&d, &t.path().join("salida"));
    let g = a.grafo().unwrap();
    let busca = |n: &str| match g.buscar(n)[..] { [x] => x, ref v => panic!("{n}: {:?}", v.iter().map(|x| g.id(*x)).collect::<Vec<_>>()) };
    let (pedir, sumar) = (busca("Puente.pedir"), busca("Java_es_prueba_Puente_sumar"));
    // De Java a lo que hay detrás de su biblioteca, por el nombre: seguro.
    let c = g.camino(pedir, sumar).expect("no hay camino de Java a C");
    assert!(c.iter().any(|p| p.que == Relacion::Enlaza) && c.iter().all(|p| p.certeza == Certeza::Segura), "{c:?}");
    assert!(g.quien_llama(sumar).iter().any(|u| u.quien == pedir), "{:?}", g.quien_llama(sumar));
    assert_eq!(g.a_quien_llama(sumar).len(), 1, "sumar llama a limitar");
    let enlazan = |n: &str| { let n = g.buscar(n).into_iter().find(|n| g.salen(*n).iter().any(|a| a.que == Relacion::Enlaza)).unwrap_or_else(|| panic!("{n} no enlaza")); g.salen(n).iter().find(|a| a.que == Relacion::Enlaza).copied().unwrap() };
    assert_eq!(enlazan("Puente.saludo").a, busca("Java_es_prueba_Puente_saludo"));
    // Por la tabla que se registra: el nombre y la firma coinciden, pero que se registre en esa clase se deduce.
    let r = enlazan("Puente.registrada");
    assert_eq!(r.certeza, Certeza::Deducida);
    assert!(g.llegan(r.a).any(|a| a.que == Relacion::Cita && a.fuente == lev_comun::grafo::Fuente::Datos));
    assert_eq!(g.aristas.iter().filter(|a| a.que == Relacion::Enlaza).count(), 3);
}

#[test]
fn la_consola_pregunta_y_exporta() {
    let t = tempfile::tempdir().unwrap();
    let p = t.path().join("ventas");
    corre(Command::new("gcc").args(["-O2", "-w", "-o"]).arg(&p).arg(fuente("grafo/ventas.c")));
    let a = abrir(&p, &t.path().join("salida"));
    let g = a.grafo().unwrap();
    let di = |q: Pregunta| consultar(g, &Pregunta { saltos: 1, tope: 200, ..q }).map(|r| r.texto);
    let si = |t: &str| Some(t.to_string());
    let r = di(Pregunta { quien_llama: si("importe"), ..Default::default() }).unwrap();
    assert!(r.contains("informar · función · f@") && !r.contains("main"), "{r}");
    let r = di(Pregunta { quien_usa: si("abiertas"), ..Default::default() }).unwrap();
    assert!(["nueva", "doble", "triple"].iter().all(|f| r.contains(f)) && !r.contains("rebajar"), "{r}");
    let r = di(Pregunta { camino: Some(vec!["main".into(), "sumar".into()]), ..Default::default() }).unwrap();
    assert!(r.contains("informar") && r.lines().count() == 3, "{r}");
    let r = di(Pregunta { camino: Some(vec!["sumar".into(), "main".into()]), ..Default::default() }).unwrap();
    assert!(r.starts_with("No se conoce ningún camino"), "{r}");
    assert!(di(Pregunta { usa: si("no_existe"), ..Default::default() }).unwrap_err().contains("No hay nada"));
    assert!(di(Pregunta { usa: si("estructura_"), ..Default::default() }).is_err(), "con varias hay que decir cuál");
    let r = di(Pregunta { usa: si("rebajar"), solo_seguras: true, ..Default::default() }).unwrap();
    assert!(r.contains("escalones") && !r.contains("deducida"), "{r}");
    for f in Formato::TODOS {
        let x = t.path().join(format!("g.{}", f.extension()));
        di(Pregunta { exportar: Some(x.clone()), ..Default::default() }).unwrap();
        assert_eq!(std::fs::read_to_string(&x).unwrap(), exportar(g, f));
        di(Pregunta { vecinos: si("informar"), exportar: Some(x.clone()), ..Default::default() }).unwrap();
        let s = std::fs::read_to_string(&x).unwrap();
        assert!(s.contains("importe") && !s.contains("rebajar"), "{s}");
    }
    assert!(di(Pregunta { exportar: Some(t.path().join("g.png")), ..Default::default() }).is_err());
    let j: serde_json::Value = serde_json::from_str(&exportar(g, Formato::Json)).unwrap();
    assert_eq!((j["nodos"].as_array().unwrap().len(), j["relaciones"].as_array().unwrap().len()), (g.nodos.len(), g.aristas.len()));
}

#[test]
fn net_y_su_biblioteca_se_enlazan() {
    let Some(sdk) = std::env::var_os("LEVIATHAN_DOTNET").map(PathBuf::from).filter(|p| p.join("dotnet").is_file()) else { return eprintln!("sin .NET: no se prueba P/Invoke") };
    let en = |d: &str, n: &str| std::fs::read_dir(sdk.join(d)).unwrap().flatten().map(|e| e.path().join(n)).filter(|p| p.is_file()).max().unwrap_or_else(|| panic!("falta {n}"));
    let t = tempfile::tempdir().unwrap();
    let d = t.path().join("app");
    std::fs::create_dir(&d).unwrap();
    corre(Command::new(sdk.join("dotnet")).env("DOTNET_CLI_TELEMETRY_OPTOUT", "1").env("DOTNET_CLI_HOME", t.path()).arg(en("sdk", "Roslyn/bincore/csc.dll"))
        .args(["-noconfig", "-nostdlib", "-nologo", "-target:library", "-optimize"]).arg(format!("-r:{}", en("shared/Microsoft.NETCore.App", "System.Private.CoreLib.dll").display()))
        .arg(format!("-out:{}", d.join("Caja.dll").display())).arg(fuente("grafo/Caja.cs")));
    corre(Command::new("gcc").args(["-O2", "-w", "-s", "-shared", "-fPIC", "-o"]).arg(d.join("libcaja.so")).arg(fuente("grafo/caja.c")));
    let a = abrir(&d, &t.path().join("salida"));
    let g = a.grafo().unwrap();
    let nativa = |n: &str| g.buscar(n).into_iter().find(|x| { let x = &g.nodos[*x as usize]; x.nombre == n && x.clase == Clase::Funcion && x.dir().is_some() }).unwrap_or_else(|| panic!("no está {n}"));
    let gestionada = |n: &str| match g.buscar(n)[..] { [x] => x, ref v => panic!("{n}: {:?}", v.iter().map(|x| g.id(*x)).collect::<Vec<_>>()) };
    let (pagar, recibo) = (gestionada("Caja.Pagar"), gestionada("Caja.Recibo"));
    // `Abrir` tiene otro nombre al otro lado: lo dice su `EntryPoint`.
    for n in ["cobrar", "caja_abrir"] {
        let c = g.camino(pagar, nativa(n)).unwrap_or_else(|| panic!("no hay camino a {n}"));
        assert!(c.iter().any(|p| p.que == Relacion::Enlaza) && c.iter().all(|p| p.certeza == Certeza::Segura), "{c:?}");
        assert!(g.quien_llama(nativa(n)).iter().any(|u| u.quien == pagar), "{n}");
        assert!(g.camino(recibo, nativa(n)).is_none());
    }
    // Lo que no está se queda en algo de fuera; código, solo el de esas dos.
    let enlazadas: BTreeSet<u32> = g.aristas.iter().filter(|a| a.que == Relacion::Enlaza && g.nodos[a.a as usize].clase == Clase::Funcion).map(|a| a.a).collect();
    assert_eq!(enlazadas, BTreeSet::from([nativa("cobrar"), nativa("caja_abrir")]));
    let imprimir = gestionada("Caja.imprimir");
    assert!(g.salen(imprimir).iter().all(|a| g.nodos[a.a as usize].clase == Clase::Importacion), "{:?}", g.salen(imprimir));
}
