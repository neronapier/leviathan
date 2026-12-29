//! Lo que dice el grafo de un programa del que se conoce la verdad: ni falta ni sobra ninguna relación.
mod comun;
use lev_comun::grafo::{Certeza, Clase, Grafo, Relacion};
use std::collections::BTreeSet;

fn propias(g: &Grafo, que: &[Relacion]) -> BTreeSet<String> {
    let n = |k: u32| { let s = &g.nodos[k as usize].nombre; let s = s.strip_prefix("Comercio.").unwrap_or(s); s.strip_prefix("Tienda.").unwrap_or(s).to_string() };
    let suyo = |k: u32| !matches!(g.nodos[k as usize].clase, Clase::Importacion | Clase::Cadena | Clase::Programa);
    g.aristas.iter().filter(|a| que.contains(&a.que) && suyo(a.a)).map(|a| format!("{} {}{} {}", n(a.de), a.que.clave(), if a.certeza == Certeza::Segura { "" } else { "?" }, n(a.a))).collect()
}
/// De `p.Valor()` con `p` de tipo `Pan` el compilador solo escribe la ranura, que es de `Articulo`: por eso es deducida.
const VERDAD: &str = "
    Articulo.Ver llama? Articulo.Valor
    Libro..ctor llama Articulo..ctor
    Libro.Ver llama Articulo.Ver
    Pan..ctor llama Articulo..ctor
    Pan.Valor llama Redondear
    Sumar llama? IPrecio.Valor
    Recursiva llama Recursiva
    Pares llama Redondear
    Luego llama? Articulo.Valor
    Pagar llama cobrar
    Main llama Libro..ctor
    Main llama Pan..ctor
    Main llama Articulo.set_Clase
    Main llama? Articulo.Ver
    Main llama Sumar
    Main llama? Articulo.Valor
    Main llama Doble
    Main llama Redondear
    Main llama Recursiva
    Main cita Redondear
    Main llama Pares
    Main llama Luego
    Main llama Pagar
    Articulo..ctor escribe Articulo.baseImp
    Libro.Valor lee Articulo.baseImp
    Pan.Valor lee Articulo.baseImp
    Libro.Ver lee Libro.Vendidos
    Libro.Ver escribe Libro.Vendidos
    Sumar lee total
    Sumar escribe total
    Pagar lee total
    Articulo hereda IPrecio
    Libro hereda Articulo
    Pan hereda Articulo
    Articulo.Valor hereda IPrecio.Valor
    Libro.Valor hereda Articulo.Valor
    Pan.Valor hereda Articulo.Valor
    Libro.Ver hereda Articulo.Ver
";

#[test]
fn verdad_conocida() {
    let Some(sdk) = comun::sdk() else { return };
    let w = comun::carpeta("grafo");
    std::fs::create_dir_all(w.join("a")).unwrap();
    comun::proyecto("tienda", "cs", &w.join("a"));
    for conf in ["Debug", "Release"] {
        comun::compilar(&sdk, &w.join("a"), conf, &w.join(conf));
        let s = lev_dotnet::decompilar(&std::fs::read(w.join(conf).join("tienda.dll")).unwrap()).unwrap();
        let g = s.grafo.clone().acabar();
        use Relacion::*;
        let v: BTreeSet<String> = VERDAD.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
        let hay = propias(&g, &[Llama, Cita, Lee, Escribe, Hereda]);
        assert!(v == hay, "{conf}\nfaltan: {:#?}\nsobran: {:#?}", v.difference(&hay).collect::<Vec<_>>(), hay.difference(&v).collect::<Vec<_>>());
        let f = &s.grafo.fronteras;
        assert_eq!((f.len(), f[0].biblioteca.as_str(), &f[0].nombres[..]), (1, "caja", &["cobrar".to_string()][..]));
        let uno = |t: &str| { let v = g.buscar(t); assert_eq!(v.len(), 1, "{conf} {t}"); v[0] };
        let usa: BTreeSet<_> = g.quien_usa(uno("Comercio.Pan")).iter().filter(|u| u.que == Usa).map(|u| g.nodos[u.quien as usize].nombre.as_str()).collect();
        assert_eq!(usa, ["Comercio.Tienda.Luego", "Comercio.Tienda.Main"].into());
        assert_eq!(g.nodos[g.quien_usa(uno("articulo "))[0].quien as usize].nombre, "Comercio.Articulo.Ver");
        // Cada cosa, en la línea donde se declara.
        for n in g.nodos.iter().filter(|n| n.nombre.starts_with("Comercio.") && matches!(n.clase, Clase::Clase | Clase::Tipo | Clase::Funcion | Clase::Campo)) {
            let t: Vec<&str> = s.archivos.iter().find(|a| a.ruta == g.nodos[n.archivo as usize].nombre).unwrap().texto.lines().collect();
            let p = n.nombre.strip_suffix("..ctor").unwrap_or(&n.nombre).rsplit('.').next().unwrap();
            let p = p.strip_prefix("get_").or(p.strip_prefix("set_")).unwrap_or(p);
            assert!(n.linea > 0 && t[n.linea as usize - 1].contains(p), "{conf}: {} en la línea {} de {}", n.nombre, n.linea, g.nodos[n.archivo as usize].nombre);
        }
    }
}
