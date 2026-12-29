//! Con todos los nombres cambiados, el programa hace lo mismo; y lo que no se puede cambiar se dice.
use lev_comun::grafo::{escrito::{renombrar, variables}, guiones, renombrar::Pedidos, Clase, Obra};
use std::process::Command;

fn corre(t: &str, nombre: &str) -> Option<String> {
    let d = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("renombrar");
    std::fs::create_dir_all(&d).unwrap();
    let f = d.join(format!("{nombre}.lua"));
    std::fs::write(&f, t).unwrap();
    let s = Command::new("timeout").args(["30", "lua"]).arg(&f).output().unwrap();
    if !s.status.success() { println!("{nombre}: {}", String::from_utf8_lossy(&s.stderr)); return None }
    Some(String::from_utf8_lossy(&s.stdout).into_owned())
}
fn todos(o: &Obra, ruta: &str, t: &str) -> Pedidos {
    let mut v: Pedidos = o.nodos().iter().filter_map(|n| {
        let c = n.nombre.rsplit('.').next().unwrap();
        matches!(n.clase, Clase::Clase | Clase::Funcion | Clase::Campo | Clase::Dato).then(|| (n.id.clone(), format!("zm_{c}z")))
    }).collect();
    v.extend(variables(ruta, t, o.nodos().iter()).into_iter().enumerate().map(|(k, x)| (x.id, format!("zl_{k}z"))));
    v
}
#[test]
fn todo_cambiado() {
    let mut n_total = 0;
    for f in std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programas")).unwrap().flatten() {
        let f = f.path();
        if f.is_dir() { continue }
        let n = f.file_stem().unwrap().to_string_lossy().into_owned();
        let t = std::fs::read_to_string(&f).unwrap();
        let ruta = format!("{n}.lua");
        let Some(a) = corre(&t, &n) else { println!("{n}: no es de esta versión de Lua"); continue };
        let o = guiones::grafo([(ruta.as_str(), t.as_str())].into_iter());
        let ped = todos(&o, &ruta, &t);
        let (mut x, mut o2) = (t.clone(), o.clone());
        let (no, notas) = renombrar(&mut [(&ruta, &mut x)], &mut o2, &ped);
        println!("{n}: {} de {} cambiados\n{no:#?}\n{notas:?}", ped.len() - no.len(), ped.len());
        assert!(no.iter().all(|x| ["del lenguaje", "propio lenguaje", "algo de fuera", "biblioteca de Lua"].iter().any(|m| x.1.contains(m))), "{no:#?}");
        n_total += ped.len() - no.len();
        let mut b = corre(&x, &format!("{n}_r")).unwrap_or_else(|| panic!("{x}"));
        for (id, y) in &ped { b = b.replace(y.as_str(), id.rsplit(['.', '|', '@']).next().unwrap().split('~').next().unwrap()) }
        // El orden de `pairs` depende de las claves.
        let letras = |t: &str| { let mut v: Vec<char> = t.chars().collect(); v.sort_unstable(); v };
        assert!(a == b || letras(&a) == letras(&b), "{a}\n{b}\n{x}");
    }
    assert!(n_total > 60, "{n_total}");
}
#[test]
fn cada_uso_y_solo_los_suyos() {
    let t = "local M = {}\nlocal x = 1\nlocal function f(x)\n  local x = x + 1\n  for i = x, x + 2 do local x = i; print(x) end\n  repeat local y = x; until y > 1\n  return x\nend\nCaja = { saldo = 3, [\"otro\"] = x }\nfunction Caja:ver() return self.saldo + x end\nfunction M.dar() return Caja:ver(), f(x) end\nfunction love.update(dt) end\nreturn M\n";
    let con = |p: &[(&str, &str)]| {
        let mut o = guiones::grafo([("a.lua", t)].into_iter());
        let mut x = t.to_string();
        let (no, _) = renombrar(&mut [("a.lua", &mut x)], &mut o, &p.iter().map(|x| (x.0.to_string(), x.1.to_string())).collect());
        (x, o, no)
    };
    let (x, o, no) = con(&[("d@a.x", "uno"), ("f@a.f", "contar"), ("t@a.Caja", "Hucha"), ("f@a.Caja.ver", "mirar"), ("k@a.Caja.saldo", "dinero"), ("f@a.dar", "entregar"), ("v@f@a.f|i", "paso")]);
    assert_eq!(no, vec![], "{:#?}", o.nodos().iter().map(|n| (&n.id, n.linea)).collect::<Vec<_>>());
    assert_eq!(x, "local M = {}\nlocal uno = 1\nlocal function contar(x)\n  local x = x + 1\n  for paso = x, x + 2 do local x = paso; print(x) end\n  repeat local y = x; until y > 1\n  return x\nend\nHucha = { dinero = 3, [\"otro\"] = uno }\nfunction Hucha:mirar() return self.dinero + uno end\nfunction M.entregar() return Hucha:mirar(), contar(uno) end\nfunction love.update(dt) end\nreturn M\n");
    for (i, n, dice) in [("d@a.x", "end", "no sirve"), ("v@f@a.f|x", "i", "ya hay otro"), ("v@f@a.Caja.ver|self", "yo", "lo pone el lenguaje"), ("f@a.f", "Caja", "ya hay otro"), ("m@a", "b", "se llama como su archivo")] {
        let (x, _, no) = con(&[(i, n)]);
        assert!(no.len() == 1 && no[0].1.contains(dice), "{i} {n}: {no:?}");
        assert_eq!(x, t);
    }
    let id = guiones::grafo([("a.lua", t)].into_iter()).nodos().iter().find(|n| n.nombre.ends_with("update")).unwrap().id.clone();
    assert!(con(&[(&id, "cambiar")]).2.len() == 1);
}
