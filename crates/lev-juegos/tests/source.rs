//! Source: VPK, GMA, mapas y texturas.
use lev_juegos::{Extraido, Informe, Memoria, Motor, detectar, extraer};
#[path = "comun/cc.rs"]
mod cc;
#[path = "comun/so.rs"]
mod so;

fn abre(v: Vec<(&str, Vec<u8>)>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Memoria::nueva(v.into_iter().map(|(n, d)| (n.to_string(), d))), &mut |x| s.push(x));
    (s, i)
}
fn dato<'a>(v: &'a [Extraido], r: &str) -> &'a [u8] {
    &v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>())).datos
}
fn dice(i: &Informe, t: &str) -> bool {
    i.notas.iter().any(|n| n.contains(t))
}
const NUT: &[u8] = b"function Abre() {\n    printl(\"abierto\");\n}\n";

#[test]
fn vpk_en_sus_dos_versiones() {
    for v in [1, 2] {
        for previo in [0, 5, 500] {
            let b = so::vpk(v, &[("nut", "scripts/vscripts", "puerta", NUT), (" ", " ", "LEEME", b"hola"), ("lua", "lua", "menu", &cc::lua())], previo);
            let (s, i) = abre(vec![("juego/gameinfo.txt", so::FICHA.to_vec()), ("juego/pak01_dir.vpk", b)]);
            assert_eq!(i.notas, Vec::<String>::new());
            assert_eq!(dato(&s, "juego/pak01_dir.vpk/scripts/vscripts/puerta.nut"), NUT);
            assert_eq!(dato(&s, "juego/pak01_dir.vpk/LEEME"), b"hola");
            assert_eq!(dato(&s, "juego/pak01_dir.vpk/lua/menu.lua"), b"-- Lua 5.1\nprint(\"hola\")\n");
        }
    }
    let d = &detectar(&Memoria::nueva([("gameinfo.txt".to_string(), so::FICHA.to_vec())]))[0];
    assert_eq!((d.motor, &*d.version, &*d.evidencias[0]), (Motor::Source, "1", "ficha del juego: Faro (gameinfo.txt)"));
}
#[test]
fn vpk_partido_y_danado() {
    let mut b = so::vpk(1, &[("txt", "a", "b", b"contenido")], 0);
    let i = b.windows(2).position(|x| x == [0xff, 0x7f]).unwrap();
    b[i..i + 2].copy_from_slice(&[0, 0]);
    let (s, i) = abre(vec![("p_dir.vpk", b.clone()), ("p_000.vpk", b"contenido".to_vec())]);
    assert_eq!(dato(&s, "p_dir.vpk/a/b.txt"), b"contenido");
    assert_eq!(i.notas, Vec::<String>::new());
    let (s, i) = abre(vec![("p_dir.vpk", b.clone())]);
    assert!(s.len() == 1 && dice(&i, "faltan 1 de sus archivos de datos"), "{:?}", i.notas);
    let (_, i) = abre(vec![("p_dir.vpk", b), ("p_000.vpk", b"contenidO".to_vec()), ("q.vpk", b"otra cosa".to_vec())]);
    assert!(dice(&i, "1 archivos no coinciden con su suma") && dice(&i, "q.vpk: no tiene su índice"), "{:?}", i.notas);
}
#[test]
fn mapa_texturas_y_cifrados() {
    let ent = b"{\n\"classname\" \"logic_relay\"\n\"OnTrigger\" \"puerta,Open,,0,-1\"\n}\n\0";
    // Un ZIP sin comprimir con un guion dentro.
    let zip = {
        let n = b"scripts/a.nut";
        let c = [&[20, 0, 0, 0, 0, 0, 0, 0, 0, 0][..], &so::crc(NUT).to_le_bytes(), &(NUT.len() as u32).to_le_bytes(), &(NUT.len() as u32).to_le_bytes(), &[n.len() as u8, 0, 0, 0]].concat();
        let dir = [&b"PK\x01\x02\x14\0"[..], &c, &[0; 14], n].concat();
        let o = [&b"PK\x03\x04"[..], &c, n, NUT].concat();
        [&o[..], &dir, b"PK\x05\x06\0\0\0\0\x01\0\x01\0", &(dir.len() as u32).to_le_bytes(), &(o.len() as u32).to_le_bytes(), &[0, 0]].concat()
    };
    let (s, i) = abre(vec![("maps/faro.bsp", so::mapa(ent, &zip)), ("a.vtf", so::vtf(2)), ("b.vtf", so::vtf(5)), ("scripts/x.nuc", vec![1, 2, 3]), ("scripts/y.nut", NUT.to_vec())]);
    assert_eq!(dato(&s, "maps/faro.bsp.entidades.txt"), &ent[..ent.len() - 1]);
    assert_eq!(dato(&s, "maps/faro.bsp.contenido/scripts/a.nut"), NUT);
    assert_eq!(dato(&s, "scripts/y.nut"), NUT);
    for (n, k) in [("a.vtf_0.png", 0), ("a.vtf_1.png", 4), ("b.vtf_1.png", 4)] {
        let p = image::load_from_memory(dato(&s, n)).unwrap().into_rgba8();
        assert_eq!(p.pixels().map(|p| p.0).collect::<Vec<_>>(), (k..k + 4).map(|i| [i, 100, 200, 255]).collect::<Vec<_>>(), "{n}");
    }
    assert!(dice(&i, "1 guiones .nuc de Squirrel cifrados"), "{:?}", i.notas);
}
#[test]
fn complemento() {
    let mut b = b"GMAD\x03".to_vec();
    b.extend([0; 16]);
    b.extend(b"\0Puerta\0Una puerta\0Gonzales Alberto\0\x01\0\0\0");
    let archivos: [(&str, &[u8]); 2] = [("lua/autorun/puerta.lua", b"print('hola')\n"), ("../../fuera.lua", b"x = 1")];
    for (i, (n, d)) in archivos.iter().enumerate() {
        b.extend((i as u32 + 1).to_le_bytes());
        b.extend([n.as_bytes(), b"\0"].concat());
        b.extend((d.len() as u64).to_le_bytes());
        b.extend(so::crc(d).to_le_bytes());
    }
    b.extend([0; 4]);
    archivos.iter().for_each(|x| b.extend(x.1));
    let (s, i) = abre(vec![("p.gma", b)]);
    assert_eq!(dato(&s, "p.gma/lua/autorun/puerta.lua"), b"print('hola')\n");
    assert_eq!(dato(&s, "p.gma/complemento.txt"), b"Puerta\nUna puerta\nGonzales Alberto");
    assert_eq!(i.notas, Vec::<String>::new());
    assert!(s.iter().all(|x| x.ruta.starts_with("p.gma/") && x.ruta.split('/').all(|p| p != "..")));
}
#[test]
fn hostiles() {
    let base = [
        ("a_dir.vpk", so::vpk(2, &[("nut", "s", "a", NUT), ("vtf", "..", "../b", &so::vtf(3))], 3)),
        ("m.bsp", so::mapa(b"{\n}\n\0", b"PK\x05\x06\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0")),
        ("t.vtf", so::vtf(4)),
    ];
    let mut n = 7u64;
    let mut azar = |t: usize| { n = n.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1); (n >> 33) as usize % t };
    for _ in 0..1500 {
        let mut v = base.to_vec();
        for (_, b) in &mut v {
            for _ in 0..1 + azar(4) {
                let i = azar(b.len().min(1200));
                if azar(12) == 0 { b.truncate(i.max(1)) } else { b[i] = [0, 1, 0x7f, 0xff, azar(256) as u8][azar(5)] }
            }
        }
        let (s, _) = abre(v);
        assert!(s.iter().all(|x| x.ruta.split('/').all(|p| p != ".." && !p.is_empty())));
        assert!(s.iter().map(|x| x.datos.len()).sum::<usize>() < 64 << 20);
    }
}
