//! Lo que dice el grafo de un programa del que se conoce la verdad: ni falta ni sobra ninguna relación.
use lev_comun::grafo::{Certeza, Clase, Relacion};
use luna_core::{runtime::Value, version::LuaVersion, vm::Vm};
use std::collections::BTreeSet;

const FUENTE: &str = include_str!("programas/grafo/tienda.lua");
/// `M` es lo que entrega el módulo: `M.principal` es `principal`. `self` es solo costumbre: sus llamadas se deducen.
const VERDAD: &str = "
    Articulo.nuevo usa Articulo
    Articulo.nuevo escribe Articulo.base
    Articulo.valor lee? Articulo.base
    Articulo.valor lee IVA
    Articulo.ver llama? Articulo.valor
    Libro hereda Articulo
    Libro.valor hereda Articulo.valor
    Libro.valor lee? Articulo.base
    sumar llama? Articulo.ver
    sumar lee total
    sumar escribe total
    recursiva llama recursiva
    principal usa Articulo
    principal usa Libro
    principal llama Articulo.nuevo
    principal llama? Articulo.ver
    principal llama Libro.valor
    principal lee total
    principal llama sumar
    principal llama redondear
    principal llama recursiva
    cada llama redondear
    modulo escribe total
    modulo escribe IVA
    modulo usa Articulo
    modulo usa Libro
    modulo usa M
    modulo escribe Articulo.__index
    modulo escribe Libro.__index
";

fn compila(ver: LuaVersion, sin_nombres: bool) -> Vec<u8> {
    let mut vm = Vm::new(ver);
    let carga = if ver == LuaVersion::Lua51 { "loadstring" } else { "load" };
    let r = vm.eval(&format!("return string.dump(assert({carga}([==[{FUENTE}]==])), {sin_nombres})")).unwrap();
    let Value::Str(s) = r[0] else { panic!("sin volcado") };
    s.as_bytes().to_vec()
}

#[test]
fn verdad_conocida() {
    for ver in [LuaVersion::Lua51, LuaVersion::Lua52, LuaVersion::Lua53, LuaVersion::Lua54, LuaVersion::Lua55] {
        let s = lev_lua::decompilar(&compila(ver, false)).unwrap();
        assert!(s.notas.is_empty(), "{:?}", s.notas);
        let g = s.grafo.clone().acabar();
        let n = |k: u32| { let x = &g.nodos[k as usize]; if x.clase == Clase::Modulo { "modulo".into() } else { x.nombre.trim_start_matches("principal.").to_string() } };
        let suyo = |k: u32| !matches!(g.nodos[k as usize].clase, Clase::Importacion | Clase::Cadena | Clase::Programa);
        let hay: BTreeSet<String> = g.aristas.iter().filter(|a| a.que != Relacion::Contiene && suyo(a.a)).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect();
        let v: BTreeSet<String> = VERDAD.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        assert!(v == hay, "{ver:?}\nfaltan: {:#?}\nsobran: {:#?}\n{}", v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>(), s.archivos[0].texto);
        let t: Vec<&str> = s.archivos[0].texto.lines().collect();
        for x in g.nodos.iter().filter(|x| x.clase == Clase::Funcion) {
            assert!(x.linea > 0 && t[x.linea as usize - 1].contains(x.nombre.rsplit('.').next().unwrap()), "{} en la línea {}", x.nombre, x.linea);
        }
        let quien = |t: &str| g.quien_usa(g.por_id(t).unwrap_or_else(|| panic!("{t}"))).iter().map(|u| n(u.quien)).collect::<BTreeSet<_>>();
        assert_eq!(quien("i@lib.json.escribe"), ["principal".to_string()].into());
        assert_eq!(quien("i@math.floor"), ["redondear".to_string()].into());
        // Sin nombres de depuración quedan los de las globales, los campos y las tablas.
        let s = lev_lua::decompilar(&compila(ver, true)).unwrap();
        let g = s.grafo.acabar();
        assert!(g.nodos.iter().any(|x| x.nombre.ends_with(".principal") && x.clase == Clase::Funcion), "{ver:?}");
        assert_eq!(g.nodos.iter().filter(|x| x.clase == Clase::Funcion).count(), 9, "{ver:?}");
    }
}
