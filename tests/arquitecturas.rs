//! Cada procesador en la aplicación: identificar el archivo, su ficha, hallar las funciones, decompilarlas y verificarlas.
//! Y lo mismo con la imagen de memoria del programa, sin formato que diga nada de ella.
use leviathan::{analisis::Control, bruto::{envolver, Bruto, Maquina}, ficha, identificar::{identificar_bytes, Clase}, nativo::decompilar, verificar::{Nivel, Opciones}};

#[path = "../crates/lev-nucleo/tests/comun/enlazar.rs"]
mod enlazar;

const FUENTE: &str = include_str!("../crates/lev-nucleo/tests/comun/propio.c");

/// Funciones y las que no llegan a N2; ninguna puede ser incorrecta.
fn contar(que: &str, b: &[u8]) -> (Vec<String>, Vec<String>) {
    let (_, inf, _) = decompilar(b, "p", &Opciones::default(), &Control::default()).unwrap_or_else(|e| panic!("{que}: {e}"));
    let mal: Vec<_> = inf.iter().filter(|i| i.diverge).map(|i| (&i.nombre, &i.contraejemplo)).collect();
    assert!(mal.is_empty(), "{que}: {mal:?}");
    let faltan: Vec<String> = inf.iter().filter(|i| matches!(i.nivel, Nivel::N0 | Nivel::N1)).map(|i| i.nombre.clone()).collect();
    for i in inf.iter().filter(|i| matches!(i.nivel, Nivel::N0 | Nivel::N1)) {
        println!("  {que} {}: {:?}", i.nombre, i.limitaciones);
    }
    println!("{que}: {} funciones, {} en N2", inf.len(), inf.len() - faltan.len());
    (inf.into_iter().map(|i| i.nombre).collect(), faltan)
}

fn compilar(destino: &[&str], extra: &[&str]) -> Vec<u8> {
    // clang no trae m68k: los objetos están hechos (véase `a_mano.s`).
    if destino == ["m68k"] {
        let o: &[u8] = if extra.is_empty() { include_bytes!("../crates/lev-nucleo/tests/comun/m68k/propio-O2.o") } else { include_bytes!("../crates/lev-nucleo/tests/comun/m68k/propio-sin-tablas.o") };
        return enlazar::enlazar(o.to_vec());
    }
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("p.c"), FUENTE).unwrap();
    // `lld` no enlaza SPARC de 32 bits.
    let aparte = destino[0].starts_with("--target=sparc-");
    let r = std::process::Command::new("clang").current_dir(d.path()).args(destino).args(extra)
        .args(["-O2", "-nostdlib", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-fno-vectorize", "-fno-slp-vectorize", if aparte { "-c" } else { "-fuse-ld=lld" }, "-static", "-o", "p", "p.c"]).output().expect("hace falta clang");
    assert!(r.status.success(), "{destino:?}: {}", String::from_utf8_lossy(&r.stderr));
    let b = std::fs::read(d.path().join("p")).unwrap();
    if aparte { enlazar::enlazar(b) } else { b }
}

/// En x86-64 LLVM desenrolla `copia` y `hash`, con más fronteras que no se notan; y el verificador deja en N1 lo que recibe
/// un real por la pila, como `muchosf`. En PowerPC de 32 bits, `real` convierte un entero en el registro de los resultados enteros.
const X64: [&str; 3] = ["copia", "hash", "muchosf"];

/// LLVM no hace tablas de saltos para SPARC, y sus comparaciones tienen lados que no se alcanzan nunca. En 32 bits los reales
/// llegan en registros enteros, y para compararlos `cmpf` usa el de los resultados reales; en m68k, también.
const SPARC: [&str; 2] = ["elige", "busca"];

fn comprueba(maquina: Maquina, destino: &[&str]) {
    let b = compilar(destino, &[]);
    let que = maquina.clave();
    let t = identificar_bytes(&b);
    assert!(t.clase == Clase::Nativo && t.formato.starts_with("ELF"), "{que}: {}", t.formato);
    let f = ficha::analizar(&b);
    assert!(f.arquitectura.starts_with("ARM de 32") && maquina == Maquina::Thumb || f.arquitectura == maquina.nombre(), "{que}: {}", f.arquitectura);
    assert!(f.decompilable.starts_with("Sí, a C"), "{que}: {}", f.decompilable);
    let (nombres, faltan) = contar(que, &b);
    for n in ["suma", "elige", "divide", "marco", "copia", "muchos"] {
        assert!(nombres.iter().any(|x| x == n), "{que}: falta {n} en {nombres:?}");
    }
    // `llama` va a un puntero cualquiera, `_start` no termina, y la frontera de los bucles de `fact` y `fbucle` no se nota: una
    // vuelta más multiplica por 1, o no acaba. Todas las demás tienen que llegar a N2.
    let sobran: Vec<_> = faltan.iter().filter(|n| !["llama", "_start", "fact", "fbucle"].contains(&n.as_str()) && !(maquina == Maquina::X86_64 && X64.contains(&n.as_str()) || maquina == Maquina::Ppc32 && *n == "real") && !(matches!(maquina, Maquina::Sparc32 | Maquina::Sparc64) && SPARC.contains(&n.as_str()) || matches!(maquina, Maquina::Sparc32 | Maquina::M68k) && *n == "cmpf")).collect();
    assert!(nombres.len() >= 21 && sobran.is_empty(), "{que}: no llegan a N2 {sobran:?}");

    // La imagen de memoria, como en un volcado. Todo en ella se puede escribir, así que una tabla de saltos no se da por
    // constante: el `switch` va aquí con comparaciones.
    let b = compilar(destino, &["-fno-jump-tables"]);
    let bin = lev_binario::cargar(&b).unwrap();
    let base = bin.regiones.iter().map(|r| r.dir).min().unwrap();
    let mut imagen = vec![];
    for r in &bin.regiones {
        let i = (r.dir - base) as usize;
        imagen.resize(imagen.len().max(i + r.tam as usize), 0);
        imagen[i..i + r.datos.len()].copy_from_slice(&r.datos);
    }
    let entrada = bin.funciones.iter().find(|f| f.nombre.as_deref() == Some("_start")).unwrap().dir & if maquina == Maquina::Thumb { !1 } else { !0 };
    let e = envolver(&imagen, Bruto { maquina, base, entrada }).unwrap();
    let (nombres, faltan) = contar(&format!("{que} sin formato"), &e);
    // Sin símbolos solo están las que `_start` alcanza, que son todas. En x86-64 hay una menos en N2 por las tres de `X64`.
    let n2 = nombres.len() - faltan.len();
    let minimo = if maquina == Maquina::X86_64 { 13 } else { 14 };
    assert!(nombres.len() >= 20 && n2 >= minimo, "{que} sin formato: {n2} de {}", nombres.len());
}

#[test]
fn x86_64() { comprueba(Maquina::X86_64, &["--target=x86_64-linux-gnu"]) }
#[test]
fn riscv64() { comprueba(Maquina::Riscv64, &["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"]) }
#[test]
fn riscv32() { comprueba(Maquina::Riscv32, &["--target=riscv32-linux-gnu", "-march=rv32gc", "-mabi=ilp32d"]) }
#[test]
fn arm32() { comprueba(Maquina::Arm32, &["--target=armv7a-linux-gnueabi", "-mcpu=cortex-a15", "-marm", "-mfloat-abi=softfp"]) }
#[test]
fn thumb() { comprueba(Maquina::Thumb, &["--target=armv7a-linux-gnueabi", "-mcpu=cortex-a15", "-mthumb", "-mfloat-abi=softfp"]) }
/// En MIPS las tablas de saltos y las direcciones pasan por la GOT, que un volcado no tiene.
const SIN_GOT: [&str; 4] = ["-mno-abicalls", "-fno-pic", "-fno-pie", "-Wl,-no-pie"];
#[test]
fn mips32el() { comprueba(Maquina::Mips32el, &[&["--target=mipsel-linux-gnu", "-march=mips32r2"], &SIN_GOT[..]].concat()) }
#[test]
fn mips32() { comprueba(Maquina::Mips32, &[&["--target=mips-linux-gnu", "-march=mips32r2"], &SIN_GOT[..]].concat()) }
#[test]
fn mips64el() { comprueba(Maquina::Mips64el, &[&["--target=mips64el-linux-gnuabi64", "-march=mips64r2"], &SIN_GOT[..]].concat()) }
#[test]
fn mips64() { comprueba(Maquina::Mips64, &[&["--target=mips64-linux-gnuabi64", "-march=mips64r2"], &SIN_GOT[..]].concat()) }
#[test]
fn sparc32() { comprueba(Maquina::Sparc32, &["--target=sparc-linux-gnu", "-fno-pic"]) }
#[test]
fn sparc64() { comprueba(Maquina::Sparc64, &["--target=sparcv9-linux-gnu", "-fno-pic"]) }
#[test]
fn m68k() { comprueba(Maquina::M68k, &["m68k"]) }
/// Sin esto, LLVM hace el `switch` con comparaciones, algunas imposibles de cumplir.
const TABLAS: [&str; 2] = ["-mllvm", "-ppc-min-jump-table-entries=4"];
#[test]
fn ppc32() { comprueba(Maquina::Ppc32, &[&["--target=powerpc-linux-gnu"], &TABLAS[..]].concat()) }
#[test]
fn ppc64() { comprueba(Maquina::Ppc64, &[&["--target=powerpc64-linux-musl", "-mabi=elfv2"], &TABLAS[..]].concat()) }
#[test]
fn ppc64le() { comprueba(Maquina::Ppc64le, &[&["--target=powerpc64le-linux-gnu", "-fno-unroll-loops"], &TABLAS[..]].concat()) }
/// Los reales de 128 bits se operan llamando a la biblioteca: con la firma de esas funciones, quien las usa llega a N2.
#[test]
fn reales_de_128_bits() {
    const C: &str = "long double suma(long double a, long double b) { return a + b; }\nint menor(long double a, long double b) { return a < b; }\nlong entera(long double a) { return a; }\ndouble corta(const long double *p) { return *p; }\n";
    for destino in [&["--target=sparcv9-linux-gnu"][..], &["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"]] {
        let d = tempfile::tempdir().unwrap();
        std::fs::write(d.path().join("p.c"), C).unwrap();
        let r = std::process::Command::new("clang").current_dir(d.path()).args(destino).args(["-O2", "-nostdlib", "-fPIC", "-shared", "-fuse-ld=lld", "-o", "p", "p.c"]).output().expect("hace falta clang");
        assert!(r.status.success(), "{destino:?}: {}", String::from_utf8_lossy(&r.stderr));
        let mut b = std::fs::read(d.path().join("p")).unwrap();
        if destino.len() == 1 {
            // En SPARC V9 lo que se reubica es la propia entrada de la PLT, tras cuatro reservadas; `lld` pone una ranura de la GOT.
            let n = |i: usize| u64::from_be_bytes(b[i..i + 8].try_into().unwrap());
            let sec = |tipo: u32, escribe: bool| (0..15).map(|k| n(40) as usize + 64 * k).find(|i| b[i + 4..i + 8] == tipo.to_be_bytes() && (n(i + 8) == 7) == escribe).unwrap();
            let (rel, plt) = (n(sec(9, false) + 24) as usize, n(sec(1, true) + 16));
            for k in 0..4 { b[rel + 16 * k..][..8].copy_from_slice(&(plt + 32 * (4 + k as u64)).to_be_bytes()) }
        }
        let (nombres, faltan) = contar(destino[0], &b);
        assert!(["suma", "menor", "entera", "corta"].iter().all(|n| nombres.iter().any(|x| x == n) && !faltan.iter().any(|x| x == n)), "{destino:?}: {nombres:?}, faltan {faltan:?}");
    }
}
