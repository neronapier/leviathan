//! Lo que dice el grafo de un programa del que se conoce la verdad: ni falta ni sobra ninguna relación.
use lev_comun::grafo::{Certeza, Clase, Relacion};
use std::collections::BTreeSet;
use std::process::Command;

const VERDAD: &str = "
    Articulo.ver llama? Articulo.valor
    Libro.__init__ llama Articulo.__init__
    Libro.ver llama Articulo.ver
    Pan.valor llama redondear
    recursiva llama recursiva
    principal usa Libro
    principal usa Pan
    principal llama Libro.__init__
    principal llama Articulo.__init__
    principal llama Libro.ver
    principal llama sumar
    principal llama Pan.valor
    principal llama doble
    principal llama redondear
    principal llama recursiva
    principal cita redondear
    anotar cita anotar.dentro
    tienda cita anotar
    tienda llama principal
    Articulo escribe Articulo.clase
    Libro escribe Libro.vendidos
    Articulo.__init__ escribe Articulo.base
    Libro.__init__ escribe Libro.leido
    Libro.valor lee Articulo.base
    Libro.valor lee IVA
    Pan.valor lee Articulo.base
    Libro.ver usa Libro
    Libro.ver lee Libro.vendidos
    Libro.ver escribe Libro.vendidos
    sumar lee total
    sumar escribe total
    principal lee total
    tienda escribe total
    tienda escribe IVA
    Libro hereda Articulo
    Pan hereda Articulo
    Libro.valor hereda Articulo.valor
    Pan.valor hereda Articulo.valor
    Libro.ver hereda Articulo.ver
";

#[test]
fn verdad_conocida() {
    let f = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas/grafo/tienda.py");
    let d = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"));
    let casa = std::env::var("HOME").unwrap_or_default();
    let mut probadas = BTreeSet::new();
    for py in ["python3".to_string(), format!("{casa}/.local/bin/python3.10"), "python3.12".into(), format!("{casa}/.local/share/uv/python/cpython-3.12-linux-x86_64-gnu/bin/python3.12")] {
        let guion = "import sys,marshal,importlib.util as u; c=compile(open(sys.argv[1]).read(),'tienda.py','exec'); open(sys.argv[2],'wb').write(u.MAGIC_NUMBER+b'\\0'*12+marshal.dumps(c)); print(sys.version_info[1])";
        let sal = d.join("grafo_tienda.pyc");
        let Ok(r) = Command::new(&py).args(["-I", "-c", guion, f]).arg(&sal).output() else { continue };
        if !r.status.success() || !probadas.insert(String::from_utf8_lossy(&r.stdout).trim().to_string()) { continue }
        let s = lev_python::decompilar(&std::fs::read(&sal).unwrap()).unwrap();
        assert!(s.notas.is_empty(), "{:?}", s.notas);
        let g = s.grafo.clone().acabar();
        let n = |k: u32| g.nodos[k as usize].nombre.trim_start_matches("tienda.").to_string();
        let suyo = |k: u32| !matches!(g.nodos[k as usize].clase, Clase::Importacion | Clase::Cadena | Clase::Programa);
        let hay: BTreeSet<String> = g.aristas.iter().filter(|a| a.que != Relacion::Contiene && suyo(a.a)).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect();
        let v: BTreeSet<String> = VERDAD.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        assert!(v == hay, "3.{:?}\nfaltan: {:#?}\nsobran: {:#?}\n{}", probadas.last(), v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>(), s.archivos[0].texto);
        let t: Vec<&str> = s.archivos[0].texto.lines().collect();
        for x in g.nodos.iter().filter(|x| matches!(x.clase, Clase::Clase | Clase::Funcion)) {
            assert!(x.linea > 0 && t[x.linea as usize - 1].contains(x.nombre.rsplit('.').next().unwrap()), "{} en la línea {}", x.nombre, x.linea);
        }
        let quien = |t: &str| g.quien_usa(g.por_id(t).unwrap_or_else(|| panic!("{t}"))).iter().map(|u| n(u.quien)).collect::<BTreeSet<_>>();
        assert_eq!(quien("i@json.dumps"), ["principal".to_string()].into());
        assert_eq!(quien("i@./caja.cobrar"), ["principal".to_string()].into());
        assert_eq!(quien("i@os.path.join"), ["principal".to_string()].into());
    }
    assert!(!probadas.is_empty(), "hace falta algún CPython para esta prueba");
    println!("versiones de Python probadas: {probadas:?}");
}
