//! Cada procesador en la aplicación: identificar el archivo, su ficha, hallar las funciones, decompilarlas y verificarlas.
//! Y lo mismo con la imagen de memoria del programa, sin formato que diga nada de ella.
use leviathan::{analisis::Control, bruto::{envolver, Bruto, Maquina}, ficha, identificar::{identificar_bytes, Clase}, nativo::decompilar, verificar::{Nivel, Opciones}};

const FUENTE: &str = include_str!("../crates/lev-nucleo/tests/comun/propio.c");

/// Funciones y las que llegan a N2 o más; ninguna puede ser incorrecta.
fn contar(que: &str, b: &[u8]) -> (Vec<String>, usize) {
    let (_, inf, _) = decompilar(b, "p", &Opciones::default(), &Control::default()).unwrap_or_else(|e| panic!("{que}: {e}"));
    let mal: Vec<_> = inf.iter().filter(|i| i.diverge).map(|i| (&i.nombre, &i.contraejemplo)).collect();
    assert!(mal.is_empty(), "{que}: {mal:?}");
    let n2 = inf.iter().filter(|i| !matches!(i.nivel, Nivel::N0 | Nivel::N1)).count();
    for i in inf.iter().filter(|i| matches!(i.nivel, Nivel::N0 | Nivel::N1)) {
        println!("  {que} {}: {:?}", i.nombre, i.limitaciones);
    }
    println!("{que}: {} funciones, {n2} en N2", inf.len());
    (inf.into_iter().map(|i| i.nombre).collect(), n2)
}

fn compilar(destino: &[&str], extra: &[&str]) -> Vec<u8> {
    let d = tempfile::tempdir().unwrap();
    std::fs::write(d.path().join("p.c"), FUENTE).unwrap();
    let r = std::process::Command::new("clang").current_dir(d.path()).args(destino).args(extra)
        .args(["-O2", "-nostdlib", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-fno-vectorize", "-fno-slp-vectorize", "-fuse-ld=lld", "-static", "-o", "p", "p.c"]).output().expect("hace falta clang");
    assert!(r.status.success(), "{destino:?}: {}", String::from_utf8_lossy(&r.stderr));
    std::fs::read(d.path().join("p")).unwrap()
}

fn comprueba(maquina: Maquina, destino: &[&str]) {
    let b = compilar(destino, &[]);
    let que = maquina.clave();
    let t = identificar_bytes(&b);
    assert!(t.clase == Clase::Nativo && t.formato.starts_with("ELF"), "{que}: {}", t.formato);
    let f = ficha::analizar(&b);
    assert!(f.arquitectura.starts_with("ARM de 32") && maquina == Maquina::Thumb || f.arquitectura == maquina.nombre(), "{que}: {}", f.arquitectura);
    assert!(f.decompilable.starts_with("Sí, a C"), "{que}: {}", f.decompilable);
    let (nombres, n2) = contar(que, &b);
    for n in ["suma", "elige", "divide", "marco", "copia", "muchos"] {
        assert!(nombres.iter().any(|x| x == n), "{que}: falta {n} en {nombres:?}");
    }
    assert!(nombres.len() >= 21 && n2 >= 18, "{que}: {n2} de {}", nombres.len());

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
    let (nombres, n2) = contar(&format!("{que} sin formato"), &e);
    // Sin símbolos solo están las que `_start` alcanza, que son todas.
    assert!(nombres.len() >= 20 && n2 >= 14, "{que} sin formato: {n2} de {}", nombres.len());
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
