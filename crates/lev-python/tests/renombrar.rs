//! Con todos los nombres cambiados, el programa hace lo mismo; y lo que no se puede cambiar se dice.
use lev_comun::grafo::{escrito::{renombrar, variables}, guiones, renombrar::Pedidos, Clase, Obra};
use std::process::Command;

fn corre(t: &str, nombre: &str) -> Option<String> {
    let d = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("renombrar");
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nombre}.py"));
    std::fs::write(&f, t).unwrap();
    let s = Command::new("timeout").args(["30", "python3", "-I"]).arg(&f).env("PYTHONHASHSEED", "0").output().unwrap();
    if !s.status.success() { println!("{nombre}: {}", String::from_utf8_lossy(&s.stderr)); return None }
    Some(String::from_utf8(s.stdout).unwrap())
}
fn version() -> u32 {
    let s = Command::new("python3").args(["-I", "-c", "import sys; print(sys.version_info[1])"]).output().unwrap();
    String::from_utf8_lossy(&s.stdout).trim().parse().unwrap()
}
/// Un nombre nuevo para todo lo que tiene uno; los miembros que se llaman igual, el mismo.
fn todos(o: &Obra, ruta: &str, t: &str) -> Pedidos {
    let p = o.padres();
    let mut v: Pedidos = o.nodos().iter().enumerate().filter_map(|(k, n)| {
        let c = n.nombre.rsplit('.').next().unwrap();
        if !matches!(n.clase, Clase::Clase | Clase::Funcion | Clase::Campo | Clase::Dato) { return None }
        let m = o.ver(p[k]).is_some_and(|p| p.clase == Clase::Clase);
        Some((n.id.clone(), format!("{}{}_{}z", if c.starts_with("__") { "__" } else { "" }, if m { "zm" } else { "zg" }, if m { c.trim_matches('_').to_string() } else { k.to_string() })))
    }).collect();
    v.extend(variables(ruta, t, o.nodos().iter()).into_iter().enumerate().map(|(k, x)| (x.id, format!("zl_{k}z"))));
    v
}
#[test]
fn todo_cambiado() {
    let mut n_total = 0;
    for f in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas")).unwrap().flatten() {
        let f = f.path();
        let n = f.file_stem().unwrap().to_string_lossy().into_owned();
        if n.strip_prefix("desde_3_").is_some_and(|x| x.parse::<u32>().unwrap() > version()) { continue }
        let t = std::fs::read_to_string(&f).unwrap();
        let ruta = format!("{n}.py");
        let o = guiones::grafo([(ruta.as_str(), t.as_str())].into_iter());
        let ped = todos(&o, &ruta, &t);
        let (mut x, mut o2) = (t.clone(), o.clone());
        let (no, notas) = renombrar(&mut [(&ruta, &mut x)], &mut o2, &ped);
        println!("{n}: {} de {} cambiados\n{no:#?}\n{notas:?}", ped.len() - no.len(), ped.len());
        assert!(no.iter().all(|x| ["dónde se declara", "del lenguaje", "propio lenguaje", "algo de fuera", "ya hay un miembro", "a alguna se le da", "no se sabe cuál es", "una clase de dentro", "su nombre al ejecutarse", "propio objeto", "reciben otro nombre"].iter().any(|m| x.1.contains(m))), "{no:#?}");
        assert!(no.len() * 3 < ped.len());
        n_total += ped.len() - no.len();
        let a = corre(&t, &n).expect("el original");
        // Lo que se busca por su nombre escrito hay que cambiarlo a mano, y así se avisa.
        if n == "desde_3_14" { assert!(notas.iter().any(|x| x.contains("«valor»"))); x = x.replace("[\"valor\"]", "[\"zm_valorz\"]") }
        let mut b = corre(&x, &format!("{n}_r")).unwrap_or_else(|| panic!("{x}"));
        for (id, y) in &ped { b = b.replace(y.as_str(), id.rsplit(['.', '|', '@']).next().unwrap().split('~').next().unwrap()) }
        // Lo que el programa ordena por su nombre sale en otro orden.
        let letras = |t: &str| { let mut v: Vec<char> = t.chars().collect(); v.sort_unstable(); v };
        assert!(a == b || n == "desde_3_14" && letras(&a) == letras(&b), "{a}\n{b}\n{x}");
        assert_eq!(o.nodos().iter().map(|n| &n.id).collect::<Vec<_>>(), o2.nodos().iter().map(|n| &n.id).collect::<Vec<_>>());
    }
    assert!(n_total > 100, "{n_total}");
}

fn con(v: &[(&str, &str)], p: &[(&str, &str)]) -> (Vec<String>, Obra, Vec<(String, String)>) {
    let mut o = guiones::grafo(v.iter().copied());
    let mut t: Vec<String> = v.iter().map(|x| x.1.to_string()).collect();
    let mut m: Vec<(&str, &mut String)> = v.iter().map(|x| x.0).zip(t.iter_mut()).collect();
    let (no, _) = renombrar(&mut m, &mut o, &p.iter().map(|x| (x.0.to_string(), x.1.to_string())).collect());
    (t, o, no)
}
#[test]
fn entre_modulos() {
    let v = [
        ("tienda/caja.py", "from dataclasses import dataclass\n__all__ = ['cobrar', 'Pago']\nIVA = 4\n@dataclass\nclass Pago:\n    importe: int\n    nota: str = ''\ndef cobrar(pago, modo=1):\n    modo = [modo for modo in range(modo)]\n    return f'{pago.importe + IVA:>{len(modo)}}'\n"),
        ("tienda/uso.py", "import tienda.caja\nfrom . import caja\nfrom .caja import cobrar, Pago as P\nfrom .caja import *\ndef usar():\n    p = P(importe=3)\n    return cobrar(p, modo=2), caja.cobrar(pago=p), tienda.caja.IVA, IVA, getattr(p, 'importe')\n"),
        ("otro.py", "from tienda.caja import cobrar\nfijar = 1\ndef f(cobrar):\n    return cobrar\n"),
    ];
    let (t, o, no) = con(&v, &[("f@tienda/caja.cobrar", "fijar"), ("t@tienda/caja.Pago", "Abono"), ("k@tienda/caja.Pago.importe", "euros"), ("d@tienda/caja.IVA", "TASA"), ("v@f@tienda/caja.cobrar|modo", "forma"), ("v@f@tienda/caja.cobrar|pago", "abono"), ("v@f@tienda/uso.usar|p", "uno")]);
    assert_eq!(no, vec![], "{:#?}", o.nodos().iter().map(|n| (&n.id, n.linea)).collect::<Vec<_>>());
    assert_eq!(t[0], "from dataclasses import dataclass\n__all__ = ['fijar', 'Abono']\nTASA = 4\n@dataclass\nclass Abono:\n    euros: int\n    nota: str = ''\ndef fijar(abono, forma=1):\n    forma = [modo for modo in range(forma)]\n    return f'{abono.euros + TASA:>{len(forma)}}'\n".replace("[modo for modo", "[forma for forma"));
    assert_eq!(t[1], "import tienda.caja\nfrom . import caja\nfrom .caja import fijar, Abono as P\nfrom .caja import *\ndef usar():\n    uno = P(euros=3)\n    return fijar(uno, forma=2), caja.fijar(abono=uno), tienda.caja.TASA, TASA, getattr(uno, 'importe')\n");
    // Donde el nombre nuevo ya está cogido, se conserva el de antes.
    assert_eq!(t[2], "from tienda.caja import fijar as cobrar\nfijar = 1\ndef f(cobrar):\n    return cobrar\n");
    let n = |i: &str| o.nodos().iter().find(|n| n.id == i).unwrap().nombre.clone();
    assert_eq!((n("k@tienda/caja.Pago.importe"), n("f@tienda/caja.cobrar")), ("tienda/caja.Abono.euros".into(), "tienda/caja.fijar".into()));
    for (i, x, dice) in [
        ("f@tienda/caja.cobrar", "IVA", "ya hay otro"), ("f@tienda/caja.cobrar", "class", "no sirve"), ("t@tienda/caja.Pago", "9a", "no sirve"), ("m@tienda/caja", "otra", "se llama como su archivo"), ("k@tienda/caja.Pago.importe", "nota", "ya hay un miembro"),
        ("v@f@tienda/caja.cobrar|modo", "pago", "ya hay otro"), ("v@f@tienda/caja.cobrar|zz", "yy", "no se declara"), ("f@nada", "algo", "ya no está"),
    ] {
        let (t, _, no) = con(&v, &[(i, x)]);
        assert!(no.len() == 1 && no[0].1.contains(dice), "{i} {x}: {no:?}");
        assert!(t.iter().zip(&v).all(|(a, b)| a == b.1));
    }
}
