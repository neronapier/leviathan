//! Prueba fuerte de ida y vuelta: C -> binario -> decompilar -> proyecto -> binario nuevo, con la misma salida.
//! gcc solo hace de compilador del programa de partida y de juez del reconstruido. Solo se ejecuta lo que sale
//! de `tests/programas`. LEV_IDA_TODO=1 recorre también -O0 y los binarios con símbolos.
use leviathan::{analisis::{analizar_con_proyecto, Control, PROYECTO}, verificar::Opciones};
use std::path::Path;
use std::process::{Command, Stdio};

/// Lo que aún no se recupera, con su causa. Si uno de estos pasa a funcionar, la prueba falla para que se quite.
const PENDIENTES: &[(&str, &str)] = &[
    ("estructuras", "una estructura devuelta en xmm0:xmm1 pierde la segunda mitad"),
    ("hilo", "variables por hilo (fs:) y setjmp"),
    ("mates", "resultado flotante de una llamada por puntero"),
    ("variables", "función variádica propia: argumentos que viajan en la pila"),
];

fn correr(ruta: &Path) -> (Option<i32>, Vec<u8>) {
    let d = ruta.parent().unwrap();
    std::fs::write(d.join("entrada"), "uno dos\n tres  cuatro\n").unwrap();
    // `timeout` corta un programa reconstruido que no termine.
    let s = Command::new("timeout").arg("5").arg(ruta).args(["uno", "dos tres"]).current_dir(d)
        .stdin(std::fs::File::open(d.join("entrada")).unwrap()).stderr(Stdio::null()).output().unwrap();
    (s.status.code(), s.stdout)
}

fn compilar(args: &[&str], fuentes: &[std::path::PathBuf], a: &Path) -> Result<(), String> {
    let s = Command::new("gcc").env("LC_ALL", "C").args(args).args(fuentes).arg("-o").arg(a).arg("-lm").output().map_err(|e| e.to_string())?;
    // Con enteros y flotantes mezclados sin decirlo, C convierte el valor donde el original copia los bits.
    let t = String::from_utf8_lossy(&s.stderr);
    let mezcla: Vec<_> = t.lines().filter(|l| l.contains("[-Wfloat-conversion]") || l.contains("floating") && l.contains("rather than") || l.contains("[-Wconversion]") && (l.contains("to ‘double’") || l.contains("to ‘float’") || l.contains("to 'double'") || l.contains("to 'float'"))).take(3).collect();
    if !mezcla.is_empty() { return Err(format!("conversión entre flotante y entero sin escribir: {}", mezcla.join(" | "))) }
    if s.status.success() { Ok(()) } else { Err(String::from_utf8_lossy(&s.stderr).lines().filter(|l| l.contains("error") || l.contains("undefined")).take(3).collect::<Vec<_>>().join(" | ")) }
}

fn ida_y_vuelta(fuente: &Path, nivel: &str, simbolos: bool) -> Result<(), String> {
    let t = tempfile::tempdir().unwrap();
    // Los dos se llaman igual: hay programas que imprimen su nombre.
    let (a, b) = (t.path().join("a/prog"), t.path().join("b/prog"));
    for x in [&a, &b] { std::fs::create_dir_all(x.parent().unwrap()).unwrap() }
    compilar(if simbolos { &["-w"][..] } else { &["-w", "-s"] }.iter().copied().chain([nivel]).collect::<Vec<_>>().as_slice(), &[fuente.to_path_buf()], &a).expect("el programa de partida debe compilar");
    let sal = t.path().join("sal");
    let op = Opciones { entradas: 40, ..Default::default() };
    analizar_con_proyecto(&a, &sal, &op, &Control::default()).map_err(|e| format!("decompilar: {e}"))?;
    let g = sal.join(PROYECTO);
    // Las mismas fuentes y opciones que declara el CMakeLists.txt generado.
    let cm = std::fs::read_to_string(g.join("CMakeLists.txt")).map_err(|e| e.to_string())?;
    let fs: Vec<_> = cm.lines().map(str::trim).filter(|l| l.ends_with(".c")).map(|l| g.join(l)).collect();
    let inc = format!("-I{}", g.join("include").display());
    compilar(&["-std=gnu17", "-O1", "-Wfloat-conversion", "-Wconversion", "-Wtraditional-conversion", "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks", "-fno-pie", "-no-pie", &inc], &fs, &b)?;
    let (x, y) = (correr(&a), correr(&b));
    if x == y { Ok(()) } else { Err(format!("salida distinta: código {:?} y {:?}\n  original:     {}\n  reconstruido: {}", x.0, y.0, String::from_utf8_lossy(&x.1).replace('\n', "|"), String::from_utf8_lossy(&y.1).replace('\n', "|"))) }
}

#[test]
fn decompilado_y_recompilado_hace_lo_mismo() {
    if Command::new("gcc").arg("--version").output().is_err() {
        eprintln!("sin gcc no se puede comprobar");
        return;
    }
    let todo = std::env::var_os("LEV_IDA_TODO").is_some();
    let mut fuentes: Vec<_> = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "c")).collect();
    fuentes.sort();
    assert!(fuentes.len() >= 24, "faltan programas de muestra");
    let (mut bien, mut mal) = (0, vec![]);
    for f in &fuentes {
        let n = f.file_stem().unwrap().to_string_lossy().into_owned();
        let pendiente = PENDIENTES.iter().find(|p| p.0 == n);
        for (nivel, sim) in if todo { &[("-O2", false), ("-O0", false), ("-O2", true), ("-O0", true)][..] } else { &[("-O2", false)] } {
            match (ida_y_vuelta(f, nivel, *sim), pendiente) {
                (Ok(()), None) => bien += 1,
                (Err(_), Some(_)) => {}
                (Err(e), None) => mal.push(format!("{n} {nivel}: {e}")),
                // Con -O0 alguno puede librarse; lo que se exige es -O2.
                (Ok(()), Some(p)) => if *nivel == "-O2" { mal.push(format!("{n} {nivel}: ya funciona; quítalo de PENDIENTES ({})", p.1)) } else { bien += 1 },
            }
        }
    }
    println!("{bien} programas con la misma salida; {} pendientes", PENDIENTES.len());
    assert!(mal.is_empty(), "{}", mal.join("\n"));
}
