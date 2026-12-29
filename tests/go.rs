//! Programas de Go propios: se compilan aquí, con y sin símbolos, y se comprueba lo que se recupera de ellos.
//! Solo se analizan. Sin `go` la prueba falla; para saltarla hay que pedirlo con LEV_SIN_GO=1.
use leviathan::{analisis::Control, modelo::Programa, nativo, verificar::{Informe, Nivel, Opciones}};
use lev_binario::go_meta::{self, AbiGo, Go};
use std::path::Path;
use std::process::Command;

fn compilar(programa: &str, arq: &str, pelado: bool, a: &Path) -> Vec<u8> {
    let d = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/go").join(programa);
    let s = Command::new("go").args(["build", "-trimpath"]).args(if pelado { &["-ldflags", "-s -w"][..] } else { &[] }).arg("-o").arg(a).arg(".").current_dir(d)
        .envs([("GOOS", "linux"), ("GOARCH", arq), ("CGO_ENABLED", "0"), ("GOFLAGS", ""), ("GOWORK", "off"), ("GOTOOLCHAIN", "local")]).output().expect("hace falta `go`; para saltar la prueba, LEV_SIN_GO=1");
    assert!(s.status.success(), "{}", String::from_utf8_lossy(&s.stderr));
    std::fs::read(a).unwrap()
}
fn sin_go() -> bool {
    let si = std::env::var_os("LEV_SIN_GO").is_some();
    if si { eprintln!("OMITIDA: LEV_SIN_GO") }
    si
}
struct Caso {
    nombre: String,
    prog: Programa,
    go: Go,
}
impl Caso {
    fn c(&self, f: &str) -> &str {
        self.prog.funciones.iter().find(|i| i.nombre == f).unwrap_or_else(|| panic!("{}: falta {f}", self.nombre)).c.as_deref().unwrap()
    }
    fn tiene(&self, f: &str, textos: &[&str]) {
        let c = self.c(f);
        for t in textos { assert!(c.contains(t), "{}: en {f} falta «{t}»\n{c}", self.nombre) }
    }
}
fn decompilar(programa: &str, arq: &str, pelado: bool) -> Caso {
    let t = tempfile::tempdir().unwrap();
    let nombre = format!("{programa}-{arq}{}", if pelado { "-pelado" } else { "" });
    let b = compilar(programa, arq, pelado, &t.path().join(&nombre));
    let go = go_meta::leer(&lev_binario::cargar(&b).unwrap()).expect("es de Go");
    let (prog, inf, _): (_, Vec<Informe>, _) = nativo::decompilar(&b, &nombre, &Opciones { entradas: 100, ..Default::default() }, &Control::default()).unwrap();
    // Ninguna función puede hacer otra cosa que el original, y ninguna se queda sin explicación.
    let mal: Vec<_> = inf.iter().filter(|i| i.diverge).map(|i| format!("{}: {:?}", i.nombre, i.contraejemplo)).collect();
    assert!(mal.is_empty(), "{nombre}: {} incorrectas\n{}", mal.len(), mal.join("\n"));
    let mudas: Vec<_> = inf.iter().filter(|i| i.nivel < Nivel::N2 && i.limitaciones.is_empty()).map(|i| &i.nombre).collect();
    assert!(mudas.is_empty(), "{nombre}: sin motivo {mudas:?}");
    // Si no se sabe con qué convenio se la llama, se dice y no pasa de N1, también cuando el C lleva tipos.
    let dudosas: std::collections::BTreeSet<String> = go.funciones.iter().filter(|f| f.1.abi == AbiGo::Desconocida).map(|f| format!("0x{:x}", f.0)).collect();
    let calladas: Vec<_> = inf.iter().filter(|i| dudosas.contains(&i.direccion) && i.nivel > Nivel::N0)
        .filter(|i| i.nivel > Nivel::N1 || !i.limitaciones.iter().any(|l| l.starts_with("Go: rutina de"))).map(|i| &i.nombre).collect();
    assert!(!dudosas.is_empty() && calladas.is_empty(), "{nombre}: convenio desconocido sin aviso {calladas:?}");
    let n2 = inf.iter().filter(|i| i.nivel >= Nivel::N2).count();
    println!("{nombre}: {} funciones, {n2} comprobadas", inf.len());
    // Que no haya incorrectas no puede salir de no comprobar nada.
    assert!(n2 * 100 >= inf.len() * 50, "{nombre}: solo {n2} de {}", inf.len());
    Caso { nombre, prog, go }
}
/// El convenio que se deduce sin símbolos tiene que ser el que dicen los símbolos.
fn mismos_convenios(con: &Go, sin: &Go) {
    let abis = |g: &Go, n: &str| { let mut v: Vec<AbiGo> = g.funciones.values().filter(|f| f.nombre == n).map(|f| f.abi).collect(); v.sort_by_key(|a| *a as u8); v };
    let nombres: std::collections::BTreeSet<&str> = con.funciones.values().map(|f| f.nombre.as_str()).filter(|n| sin.funciones.values().any(|f| f.nombre == *n)).collect();
    assert!(nombres.len() > 1500);
    let mal: Vec<_> = nombres.iter().filter(|n| abis(con, n) != abis(sin, n)).collect();
    assert!(mal.is_empty(), "convenio distinto sin símbolos: {mal:?}");
}

#[test]
fn tienda() {
    if sin_go() { return }
    for arq in ["amd64", "arm64"] {
        let (con, sin) = (decompilar("tienda", arq, false), decompilar("tienda", arq, true));
        mismos_convenios(&con.go, &sin.go);
        con.tiene("main.extremos", &["func main.extremos(l []main.Articulo) (menor float64, mayor float64, donde int, err error) [hecho: DWARF]", "l []main.Articulo: param_1 (ptr), param_2 (len)", "varios_3_2 main_extremos("]);
        con.tiene("main.dividir", &["func main.dividir(a int, b int) (c int, r int, err error)", "división entre cero"]);
        for c in [&con, &sin] {
            c.tiene("main.mostrar", &["tienda/main.go:92 [hecho: pclntab]", "tipo string", "tipo float64", "itab de *os.File como io.Writer", "\"%s %d %.2f\\n\" [deducido]", "convTstring(val string)", "ABIInternal"]);
            c.tiene("main.(*Lote).Anadir", &["m[k] = v", "tipo map[string]int", "amplía un slice"]);
            c.tiene("main.main", &["\"tuerca\" [deducido]", "tipo []main.Articulo", "convTslice(val []byte)", "índice o corte fuera de límites"]);
        }
        // Sin DWARF la firma sale de los tipos de los métodos.
        sin.tiene("main.(*Lote).Describir", &["func (*main.Lote) Describir() (string, int) [hecho: tipos]"]);
        assert!(sin.go.itabs.len() > 5 && sin.go.tipos.len() > 100, "{} itabs, {} tipos", sin.go.itabs.len(), sin.go.tipos.len());
    }
}
#[test]
fn motor() {
    if sin_go() { return }
    for (arq, pelado) in [("amd64", true), ("arm64", false)] {
        let c = decompilar("motor", arq, pelado);
        c.tiene("main.espera", &["selectgo("]);
        c.tiene("main.obrero", &["v, ok = <-c", "c <- v"]);
        c.tiene("main.main", &["makechan(t *chantype, size int) *hchan", "tipo chan main.Tarea", "go fn()", "close(c)"]);
        c.tiene("main.muchos", &["ABIInternal"]);
    }
}
/// Un archivo dañado puede dar datos absurdos, pero no detener el programa ni entretenerlo.
#[test]
fn metadatos_mutados() {
    if sin_go() { return }
    let t = tempfile::tempdir().unwrap();
    let mut bin = lev_binario::cargar(&compilar("motor", "amd64", false, &t.path().join("motor"))).unwrap();
    let sano: Vec<Vec<u8>> = bin.regiones.iter().map(|r| r.datos.clone()).collect();
    let largos: Vec<usize> = (0..sano.len()).filter(|k| !bin.regiones[*k].x && !sano[*k].is_empty()).collect();
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut azar = |n: usize| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; (s % n as u64) as usize };
    let ini = std::time::Instant::now();
    let mut leidos = 0;
    for _ in 0..150 {
        for (r, d) in bin.regiones.iter_mut().zip(&sano) { r.datos.clone_from(d) }
        for _ in 0..1 << azar(13) {
            let k = largos[azar(largos.len())];
            let p = azar(sano[k].len());
            bin.regiones[k].datos[p] = [0, 0xff, 0x80, 19, 25][azar(5)] ^ azar(2) as u8;
        }
        if azar(4) == 0 {
            let k = largos[azar(largos.len())];
            let n = azar(sano[k].len());
            bin.regiones[k].datos.truncate(n);
        }
        leidos += go_meta::leer(&bin).is_some() as u32;
    }
    assert!(leidos > 50, "solo {leidos} llegaron a leerse");
    assert!(ini.elapsed().as_secs() < 60, "{:?}", ini.elapsed());
}
