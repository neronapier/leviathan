//! Cocos2d-x, Cocos2d-js y Cocos Creator.
use lev_juegos::{Extraido, Informe, Memoria, Motor, detectar, extraer};
use std::io::Write;
#[path = "comun/cc.rs"]
mod cc;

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
/// Hoja de 4×2 píxeles en PVR 2 (RGBA de 8 bits): el valor de cada píxel es su número.
fn pvr() -> Vec<u8> {
    let mut o = vec![];
    for x in [52u32, 2, 4, 0, 0x12, 32, 32, 0, 0, 0, 0, 0x2152_5650, 1] { o.extend(x.to_le_bytes()) }
    (0..8u8).for_each(|i| o.extend([i, 0, 0, 255]));
    o
}
fn ccz(d: &[u8], largo: u32) -> Vec<u8> {
    let mut z = flate2::write::ZlibEncoder::new(vec![], flate2::Compression::default());
    z.write_all(d).unwrap();
    [&b"CCZ!\0\0\0\x01\0\0\0\0"[..], &largo.to_be_bytes(), &z.finish().unwrap()].concat()
}
fn lista(cuadros: &str) -> Vec<u8> {
    format!("<?xml version=\"1.0\"?>\n<plist version=\"1.0\"><dict><key>frames</key><dict>{cuadros}</dict><key>metadata</key><dict><key>format</key><integer>2</integer><key>textureFileName</key><string>hoja.pvr.ccz</string></dict></dict></plist>").into_bytes()
}
fn cuadro(n: &str, marco: &str, girado: bool, despl: &str, tam: &str) -> String {
    format!("<key>{n}</key><dict><key>frame</key><string>{marco}</string><key>rotated</key><{girado}/><key>offset</key><string>{despl}</string><key>sourceSize</key><string>{tam}</string></dict>")
}
fn rojos(b: &[u8]) -> (u32, u32, Vec<i32>) {
    let i = image::load_from_memory(b).unwrap().into_rgba8();
    (i.width(), i.height(), i.pixels().map(|p| if p[3] == 0 { -1 } else { p[0] as i32 }).collect())
}
fn zip(nombre: &str, d: &[u8]) -> Vec<u8> {
    let crc = !d.iter().fold(!0u32, |c, x| (0..8).fold(c ^ *x as u32, |c, _| if c & 1 != 0 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 }));
    let mut c = vec![20, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for x in [crc, d.len() as u32, d.len() as u32] { c.extend(x.to_le_bytes()) }
    c.extend((nombre.len() as u16).to_le_bytes());
    c.extend([0, 0]);
    let dir = [&b"PK\x01\x02\x14\0"[..], &c, &[0; 14], nombre.as_bytes()].concat();
    let mut o = [&b"PK\x03\x04"[..], &c, nombre.as_bytes(), d].concat();
    let i = o.len() as u32;
    o.extend(&dir);
    o.extend([&b"PK\x05\x06\0\0\0\0\x01\0\x01\0"[..], &(dir.len() as u32).to_le_bytes(), &i.to_le_bytes(), &[0, 0]].concat());
    o
}

#[test]
fn guiones_y_cifrado() {
    let mut s = 1u32;
    let ruido: Vec<u8> = (0..400).map(|_| { s = s.wrapping_mul(1_103_515_245).wrapping_add(12345); (s >> 16) as u8 }).collect();
    let (s, i) = abre(vec![
        ("assets/a.pvr.ccz", ccz(&pvr(), 84)),
        ("assets/src/main.lua", b"-- texto\nprint(1)\n".to_vec()),
        ("assets/src/app/inicio.luac", cc::lua()),
        ("assets/src/secreto.luac", [&b"XXTEA"[..], &ruido].concat()),
        ("assets/res/fondo.png", [&b"XXTEA"[..], &ruido].concat()),
        ("assets/res/oculta.pvr.ccz", b"CCZp\0\0\0\x01\0\0\0\0\0\0\0\x10....".to_vec()),
        ("assets/res/juego.zip", zip("app.escenas.Final", &cc::lua())),
        ("res/icono.png", b"de Android".to_vec()),
    ]);
    assert_eq!(dato(&s, "assets/src/main.lua"), b"-- texto\nprint(1)\n");
    assert_eq!(dato(&s, "assets/src/app/inicio.lua"), b"-- Lua 5.1\nprint(\"hola\")\n");
    assert_eq!(dato(&s, "assets/res/juego/app/escenas/Final.lua"), b"-- Lua 5.1\nprint(\"hola\")\n");
    assert!(dice(&i, "1 guiones cifrados") && dice(&i, "firma «XXTEA") && dice(&i, "1 imágenes cifradas"), "{:?}", i.notas);
    assert!(dice(&i, "textura cifrada con la clave del juego: no se abre"));
    assert!(!s.iter().any(|x| x.ruta.contains("secreto") || x.ruta.contains("icono")));
}
#[test]
fn hoja_de_sprites() {
    let p = lista(&[
        cuadro("uno.png", "{{1,0},{2,1}}", false, "{0,0}", "{4,3}"),
        // En la hoja ocupa 2×1; de pie mide 1×2.
        cuadro("girado", "{{2,1},{1,2}}", true, "{0,0}", "{1,2}"),
        cuadro("fuera", "{{3,1},{9,9}}", false, "{0,0}", "{9,9}"),
        cuadro("../../../malo", "{{0,0},{1,1}}", false, "{0,0}", "{1,1}"),
    ].concat());
    let (s, i) = abre(vec![("r/hoja.plist", p), ("r/hoja.pvr.ccz", ccz(&pvr(), 84))]);
    assert_eq!(rojos(dato(&s, "r/hoja.pvr.ccz.png")), (4, 2, (0..8).collect()));
    assert_eq!(rojos(dato(&s, "r/hoja.sprites/uno.png")), (4, 3, vec![-1, -1, -1, -1, -1, 1, 2, -1, -1, -1, -1, -1]));
    assert_eq!(rojos(dato(&s, "r/hoja.sprites/girado.png")), (1, 2, vec![7, 6]));
    assert!(dice(&i, "fuera: fuera de la hoja"));
    assert!(s.iter().all(|x| x.ruta.split('/').all(|p| p != ".." && !p.is_empty())));
}
#[test]
fn cocos_creator() {
    let paquete = br#"window.__require=function e(t,n,r){return function(){}}({Puerta:[function(e,t,n){"use strict";cc._RF.push(t,"58592oYA7lOUY9rVX5QvCJy","Puerta");n.abre=function(e){return e?1:2},cc._RF.pop()},{"./Llave":"Llave"}],Llave:[function(e,t,n){n.x=!0},{}]},{},["Puerta","Llave"]);"#;
    let indice = br#"{"uuids":["58592oYA7lOUY9rVX5QvCJ","06xvW3ERVFjIIXQOyyuFj9@6c48a"],"paths":{"0":["img/puerta",1]},"types":["cc.Texture2D","cc.SpriteFrame"]}"#;
    let v = vec![("src/settings.a1b2c.js", cc::AJUSTES.to_vec()), ("assets/main/index.a1b2c.js", paquete.to_vec()), ("assets/main/config.a1b2c.json", indice.to_vec()), ("cocos2d-js-min.0a0a0.js", b"var cc = {};".to_vec())];
    let d = &detectar(&Memoria::nueva(v.iter().map(|x| (x.0.to_string(), x.1.clone()))))[0];
    assert_eq!((d.motor, &*d.version, d.variante), (Motor::Cocos, "2", Some("Cocos Creator")));
    let (s, i) = abre(v);
    let t = String::from_utf8_lossy(dato(&s, "assets/main/index.a1b2c.modulos/Puerta.js")).into_owned();
    assert!(t.starts_with("// e = require, t = module, n = exports\n\"use strict\";\ncc._RF.push("), "{t}");
    assert!(t.contains("return e ? 1 : 2;") && !t.contains("Llave"), "{t}");
    assert!(String::from_utf8_lossy(dato(&s, "assets/main/index.a1b2c.modulos/Llave.js")).contains("n.x = true;"));
    assert!(String::from_utf8_lossy(dato(&s, "assets/main/config.a1b2c.json.recursos.csv")).ends_with(",img/puerta,cc.SpriteFrame\n"));
    assert!(dice(&i, "1 archivos de JavaScript son del propio motor"));
}
#[test]
fn hostiles() {
    let hondo = format!("<plist><dict><key>frames</key>{}", "<dict><key>a</key>".repeat(100_000));
    let bomba: String = (0..3000).map(|i| cuadro(&format!("s{i}"), "{{0,0},{1,1}}", false, "{0,0}", "{16384,16384}")).collect();
    let (s, i) = abre(vec![
        ("a.pvr.ccz", ccz(&pvr(), 84)),
        ("b.pvr.ccz", ccz(&pvr(), u32::MAX)),
        ("c.pvr.ccz", b"CCZ!".to_vec()),
        ("hondo.plist", hondo.into_bytes()),
        ("hoja.plist", lista(&bomba)),
        ("hoja.pvr.ccz", ccz(&pvr(), 84)),
        ("x.luac", b"\x1bLua\x51\0\x01\x04\x04\x04\x08\0\xff\xff\xff\xff\xff".to_vec()),
        ("y.zip", b"PK\x03\x04basura".to_vec()),
    ]);
    assert!(dice(&i, "demasiado anidada") && dice(&i, "demasiados sprites") && dice(&i, "c.pvr.ccz: truncado"), "{:?}", i.notas);
    assert!(!s.iter().any(|x| x.ruta.contains(".sprites/")));
    let mut n = 7u64;
    let mut azar = |t: usize| { n = n.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1); (n >> 33) as usize % t };
    let base = [("a.pvr.ccz", ccz(&pvr(), 84)), ("h.pvr", pvr()), ("m.luac", cc::lua()), ("z.zip", zip("a.b", &cc::lua())), ("hoja.pvr.ccz", ccz(&pvr(), 84)), ("hoja.plist", lista(&cuadro("a", "{{0,0},{2,2}}", true, "{0,0}", "{4,4}")))];
    for _ in 0..400 {
        let mut v = base.to_vec();
        for (_, b) in v.iter_mut().skip(1) {
            for _ in 0..1 + azar(4) {
                let i = azar(b.len());
                if azar(8) == 0 { b.truncate(i.max(1)) } else { b[i] = azar(256) as u8 }
            }
        }
        abre(v);
    }
}
