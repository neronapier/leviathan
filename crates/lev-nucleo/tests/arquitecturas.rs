//! Cada arquitectura de punta a punta: un programa propio, compilado aquí con clang, se carga, se
//! decompila y se verifica. Luego se altera el C a propósito y las alteraciones tienen que perder N2. N2 es
//! evidencia, no demostración: las que solo distingue un presupuesto mucho mayor se cuentan, y han de ser menos del 1 %.
mod comun;
use comun::{enlazar::enlazar, muta::mutante, Prog};
use lev_nucleo::{convenio::Convenio, func::*, generar::generar, programa::*, verificar::*};
use rayon::prelude::*;
use std::{collections::BTreeSet, sync::atomic::{AtomicUsize, Ordering::Relaxed}};

const FUENTE: &str = include_str!("comun/propio.c");
const SOLAPES: &str = include_str!("comun/solapes.c");
const TABLA_GOT: &str = include_str!("comun/tabla_got.c");
const PILA_LOCAL: &str = include_str!("comun/pila_local.c");
const DIVISION: &str = include_str!("comun/division.c");
/// Mutantes que se prueban por función. Se sabe que escapa leer un elemento antes o después de una tabla (`busca`): solo se
/// nota si ese vecino vale lo que se busca, y las lecturas que hace solo el C no se siguen.
const MUTANTES: usize = 24;
const CASOS: u64 = 200;

fn compilar(fuente: &str, destino: &[&str], optimiza: &str) -> tempfile::TempDir {
    let d = tempfile::tempdir().unwrap();
    // clang no trae m68k: los objetos están hechos (véase `a_mano.s`).
    if destino == ["m68k"] {
        let o: &[u8] = if optimiza == "-O0" { include_bytes!("comun/m68k/propio-O0.o") } else { include_bytes!("comun/m68k/propio-O2.o") };
        std::fs::write(d.path().join("p"), enlazar(o.to_vec())).unwrap();
        return d;
    }
    std::fs::write(d.path().join("p.c"), fuente).unwrap();
    // `lld` no enlaza SPARC de 32 bits.
    let aparte = destino[0].starts_with("--target=sparc-");
    let r = std::process::Command::new("clang").current_dir(d.path()).args(destino)
        .args([optimiza, "-nostdlib", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-fno-vectorize", "-fno-slp-vectorize", if aparte { "-c" } else { "-fuse-ld=lld" }, "-o", "p", "p.c"]).output().expect("hace falta clang");
    assert!(r.status.success(), "{destino:?}: {}", String::from_utf8_lossy(&r.stderr));
    if aparte {
        let p = d.path().join("p");
        std::fs::write(&p, enlazar(std::fs::read(&p).unwrap())).unwrap();
    }
    d
}

/// `exentas`: funciones que con razón se quedan en N1, siempre o solo con `-O0`.
fn comprueba(destino: &[&str], exentas: &[&str]) {
    comprueba_con(FUENTE, MUTANTES, destino, exentas)
}
fn comprueba_con(fuente: &str, mutantes: usize, destino: &[&str], exentas: &[&str]) {
    for optimiza in ["-O2", "-O0"] {
        let dir = compilar(fuente, destino, optimiza);
        let p = Prog::abrir(dir.path().join("p").to_str().unwrap());
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let c: &Convenio = p.convenio();
        let que = format!("{:?} {optimiza}", c.arq);
        let escapan = AtomicUsize::new(0);
        let r: Vec<(String, Option<String>, usize)> = dirs.par_iter().map(|d| {
            let nombre = p.func[d].clone();
            let f = construir_seguro(&p, *d).unwrap_or_else(|e| panic!("{que} {nombre}: {e:?}"));
            let c = generar(&f, &p).unwrap_or_else(|e| panic!("{que} {nombre}: {e:?}"));
            let r = comparar(&p, *d, &f, &c, CASOS);
            assert!(r.dif.is_none(), "{que} {nombre}: INCORRECTA {:?}\n{}", r.dif, c.escribir());
            let l = limitaciones(&r, 30, 1.0);
            if !l.is_empty() {
                return (nombre, Some(l.join("; ")), 0);
            }
            let n = (0..).take_while(|n| mutante(&c, *n).is_some()).count();
            let mut cazados = 0;
            for k in (0..n.min(mutantes)).map(|k| k * n / n.min(mutantes)) {
                let (g, cambio) = mutante(&c, k as i64).unwrap();
                let r = comparar(&p, *d, &f, &g, CASOS);
                if r.dif.is_some() {
                    cazados += 1;
                } else if limitaciones(&r, 30, 1.0).is_empty() {
                    // O equivale al original, o el verificador ha dado por bueno un C distinto.
                    let mas = Esfuerzo { casos: 4000, trabajo: 20_000_000, semilla: 77 };
                    if let Some(x) = comparar_con(&p, *d, &f, &g, mas).dif {
                        escapan.fetch_add(1, Relaxed);
                        println!("{que} {nombre}: ESCAPA {cambio}: {x}");
                    }
                }
            }
            (nombre, None, cazados)
        }).collect();
        let n2 = r.iter().filter(|x| x.1.is_none()).count();
        let cazados: usize = r.iter().map(|x| x.2).sum();
        let escapan = escapan.into_inner();
        println!("{que}: {} funciones, {n2} en N2, {cazados} mutantes detectados, {escapan} escapan", r.len());
        let faltan: Vec<_> = r.iter().filter(|x| x.1.is_some()).inspect(|x| println!("  N1 {}: {}", x.0, x.1.as_ref().unwrap())).map(|x| x.0.as_str()).collect();
        let nombres: BTreeSet<&str> = r.iter().map(|x| x.0.as_str()).collect();
        for n in fuente.lines().filter_map(|l| l.strip_prefix("N ")).filter_map(|l| l.split('(').next()?.split([' ', '*']).next_back()) {
            assert!(nombres.contains(n), "{que}: no se ha encontrado {n}");
        }
        let sobran: Vec<_> = faltan.iter().filter(|n| !exentas.contains(n) && !(optimiza == "-O0" && exentas.contains(&format!("{n} -O0").as_str()))).collect();
        assert!(sobran.is_empty(), "{que}: no llegan a N2 {sobran:?}");
        assert!(escapan * 100 < cazados, "{que}: escapan {escapan} mutantes de {cazados}");
        assert!(cazados > n2 * 3, "{que}: solo {cazados} mutantes detectados");
    }
}

/// `llama` va a un puntero cualquiera; `_start` no termina; en `fact`, una vuelta más en el límite multiplica por 1, y en
/// `fbucle`, con cero elementos no acabaría: no se puede ver que importe esa frontera.
const COMUNES: [&str; 4] = ["llama", "_start", "fact", "fbucle"];

#[test]
fn riscv64() {
    comprueba(&["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"], &[&COMUNES[..], &["mezclaf", "fbucle", "real", "muchosf"]].concat());
}
#[test]
fn riscv32() {
    comprueba(&["--target=riscv32-linux-gnu", "-march=rv32gc", "-mabi=ilp32d"], &[&COMUNES[..], &["mezclaf", "fbucle", "real", "muchosf"]].concat());
}
/// En ARM los `float` comparten registro de dos en dos, y con uno solo puede ser también un `double`.
#[test]
fn arm32() {
    comprueba(&["--target=armv7a-linux-gnueabihf", "-mcpu=cortex-a15", "-marm"], &[&COMUNES[..], &["fbucle", "cmpf"]].concat());
}
#[test]
fn thumb() {
    comprueba(&["--target=armv7a-linux-gnueabihf", "-mcpu=cortex-a15", "-mthumb"], &[&COMUNES[..], &["fbucle", "cmpf"]].concat());
}
#[test]
fn arm32_suave() {
    comprueba(&["--target=armv7a-linux-gnueabi", "-mcpu=cortex-a15", "-mfloat-abi=softfp"], &COMUNES);
}
/// En o32 un `float` es la mitad de un par, como en ARM; y con dos divisiones por lo mismo, la segunda trampa de divisor
/// cero nunca salta.
const O32: [&str; 5] = ["mezclaf -O0", "fbucle -O0", "cmpf -O0", "divide -O0", "dividu -O0"];
#[test]
fn mipsel() {
    comprueba(&["--target=mipsel-linux-gnu", "-march=mips32r2"], &[&COMUNES[..], &O32].concat());
}
#[test]
fn mips64el() {
    comprueba(&["--target=mips64el-linux-gnuabi64", "-march=mips64r2"], &[&COMUNES[..], &["cmpf -O0"]].concat());
}
/// En el orden mayor la mitad alta va en el primer registro.
#[test]
fn mips() {
    comprueba(&["--target=mips-linux-gnu", "-march=mips32r2"], &[&COMUNES[..], &O32].concat());
}
#[test]
fn mips64() {
    comprueba(&["--target=mips64-linux-gnuabi64", "-march=mips64r2"], &[&COMUNES[..], &["cmpf -O0"]].concat());
}
/// Un real que vuelve también en un entero es ambiguo.
const F0: [&str; 3] = ["mezclaf -O0", "real -O0", "cmpf -O0"];
/// Sin esto, LLVM hace el `switch` con comparaciones, algunas imposibles de cumplir.
const TABLAS: [&str; 2] = ["-mllvm", "-ppc-min-jump-table-entries=4"];
/// En 32 bits, pasar de entero a real usa el mismo registro que un resultado entero.
#[test]
fn ppc32() {
    comprueba(&[&["--target=powerpc-linux-gnu"], &TABLAS[..]].concat(), &[&COMUNES[..], &["real", "cmpf -O0"]].concat());
}
#[test]
fn ppc64() {
    comprueba(&[&["--target=powerpc64-linux-musl", "-mabi=elfv2"], &TABLAS[..]].concat(), &[&COMUNES[..], &F0].concat());
}
/// LLVM desenrolla `hash`: con 8 elementos justos, los dos caminos dan lo mismo y la frontera no puede notarse.
#[test]
fn ppc64le() {
    comprueba(&[&["--target=powerpc64le-linux-gnu"], &TABLAS[..]].concat(), &[&COMUNES[..], &F0, &["hash"]].concat());
}
/// Para SPARC, LLVM no hace tablas de saltos: tras `x > 2`, `x <= 4` y `x != 3` aún compara con 4, y el lado contrario no se
/// alcanza nunca.
const SIN_TABLAS: [&str; 2] = ["elige", "busca"];
/// En 32 bits los reales llegan en registros enteros: para compararlos se cargan en los reales, y f0 es también el de los
/// resultados.
#[test]
fn sparc32() {
    comprueba(&["--target=sparc-linux-gnu", "-fno-pic"], &[&COMUNES[..], &SIN_TABLAS, &F0, &["cmpf", "muchosf -O0"]].concat());
}
/// Sin instrucciones de V9.
#[test]
fn sparc32_v8() {
    comprueba(&["--target=sparc-linux-gnu", "-mcpu=v8", "-fno-pic"], &[&COMUNES[..], &SIN_TABLAS, &F0, &["cmpf", "muchosf -O0"]].concat());
}
#[test]
fn sparc64() {
    comprueba(&["--target=sparcv9-linux-gnu", "-static", "-fno-pic"], &[&COMUNES[..], &SIN_TABLAS, &F0].concat());
}
/// Las funciones con reales están escritas a mano para el 68881; las demás son de LLVM. `cmpf` compara en fp0, que es también
/// el de los resultados.
#[test]
fn m68k() {
    comprueba(&["m68k"], &[&COMUNES[..], &["cmpf"]].concat());
}
/// Todas las alteraciones de unas divisiones y multiplicaciones fundidas: en ARM64, el mínimo entre -1 no da trampa, y al
/// azar no sale nunca.
#[test]
fn division_arm64() {
    comprueba_con(DIVISION, usize::MAX, &["--target=aarch64-linux-gnu"], &["_start"]);
}
/// Todas las alteraciones de unos bucles que copian entre punteros que pueden solaparse, uno a uno o por bloques. Los que
/// desenrolla LLVM se quedan en N1 en algunas: su resto de vueltas no llega a probarse en la frontera.
const DESENROLLADOS: [&str; 7] = ["_start", "copia", "copia8", "copia4", "suma1", "mezcla", "atras"];
#[test]
fn solapes_x86_64() {
    comprueba_con(SOLAPES, usize::MAX, &["--target=x86_64-linux-gnu"], &DESENROLLADOS);
}
#[test]
fn solapes_x86_32() {
    comprueba_con(SOLAPES, usize::MAX, &["--target=i686-linux-gnu"], &DESENROLLADOS);
}
#[test]
fn solapes_arm64() {
    comprueba_con(SOLAPES, usize::MAX, &["--target=aarch64-linux-gnu"], &DESENROLLADOS);
}
#[test]
fn solapes_riscv64() {
    comprueba_con(SOLAPES, usize::MAX, &["--target=riscv64-linux-gnu", "-march=rv64gc", "-mabi=lp64d"], &["_start", "copia", "atras"]);
}
/// Proponer que un puntero caiga en la tabla de direcciones daría por incorrecto un C que está bien.
#[test]
fn tabla_got() {
    comprueba_con(TABLA_GOT, usize::MAX, &["--target=powerpc-linux-gnu", "-fPIC", "-Wl,-Bsymbolic", "-shared"], &["_start"]);
    comprueba_con(TABLA_GOT, usize::MAX, &["--target=mipsel-linux-gnu", "-march=mips32r2"], &["_start"]);
}
/// Los argumentos que una función local recibe por la pila no se pierden: el C sin ellos sería otro programa.
#[test]
fn pila_local() {
    let destino = ["--target=powerpc64le-linux-gnu"];
    comprueba_con(PILA_LOCAL, usize::MAX, &destino, &["_start"]);
    for optimiza in ["-O2", "-O0"] {
        let dir = compilar(PILA_LOCAL, &destino, optimiza);
        let p = Prog::abrir(dir.path().join("p").to_str().unwrap());
        let dirs: Vec<u64> = p.func.keys().copied().filter(|d| p.codigo(*d).is_some()).collect();
        estabilizar(&p, &dirs, |d| p.func[&d].clone(), &p.firmas, &p.exigidos);
        let d = dirs.iter().find(|d| p.func[d] == "diez").unwrap();
        let f = p.firma(*d).unwrap();
        assert_eq!((f.params.len(), f.ret), (10, Ret::Entero(64)), "{optimiza}: {f:?}");
    }
}
