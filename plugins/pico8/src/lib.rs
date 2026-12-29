//! Plugin de ejemplo: cartuchos de PICO-8 en texto (`.p8`). Separa el código Lua por pestañas y conserva el resto.
use lev_kit::{Ficha, Salida};

lev_kit::plugin!(
    Ficha { nombre: "pico8", lenguaje: "Lua (PICO-8)", compilador: "PICO-8", salida: "Lua", formatos: &["Cartucho de PICO-8"] },
    reconocer,
    decompilar
);

const MARCA: &[u8] = b"pico-8 cartridge // http";

fn reconocer(b: &[u8], _total: u64) -> Option<usize> {
    b.starts_with(MARCA).then_some(0)
}

fn decompilar(b: &[u8]) -> Result<Salida, String> {
    let mut s = Salida::default();
    let t = String::from_utf8_lossy(b).replace("\r\n", "\n");
    if t.contains('\u{fffd}') {
        s.notas.push("Hay caracteres que no son UTF-8: se muestran como �".into());
    }
    let (mut seccion, mut texto) = (String::new(), String::new());
    let mut cierra = |n: &str, t: &str| match n {
        "" => {}
        "lua" => for (k, p) in t.split("\n-->8\n").enumerate() {
            s.archivos.push((format!("pestana_{k}.lua"), p.to_string()));
        },
        n => s.archivos.push((format!("recursos/{n}.txt"), t.to_string())),
    };
    for l in t.lines() {
        match l.strip_prefix("__").and_then(|l| l.strip_suffix("__")).filter(|n| ["lua", "gfx", "gff", "label", "map", "sfx", "music"].contains(n)) {
            Some(n) => {
                cierra(&seccion, &texto);
                (seccion, texto) = (n.into(), String::new());
            }
            None => {
                texto.push_str(l);
                texto.push('\n');
            }
        }
    }
    cierra(&seccion, &texto);
    if s.archivos.iter().all(|a| !a.0.ends_with(".lua")) {
        return Err("el cartucho no tiene código".into());
    }
    Ok(s)
}
