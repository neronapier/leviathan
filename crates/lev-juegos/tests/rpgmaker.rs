//! RPG Maker con archivos propios: ninguno procede de un juego.
mod comun;
use comun::*;
use lev_juegos::rpgmaker::marshal::Marshal;
use lev_juegos::{Memoria, Motor, detectar};

// ------------------------------------------------------------------ escritura de Marshal 4.8

fn n(x: i64) -> Vec<u8> {
    match x {
        0 => vec![0],
        1..=122 => vec![x as u8 + 5],
        -123..=-1 => vec![(x - 5) as i8 as u8],
        _ => {
            let k = (1..4).find(|k| if x > 0 { x >> (8 * k) == 0 } else { x >> (8 * k) == -1 }).unwrap_or(4);
            let mut v = vec![if x > 0 { k as u8 } else { -(k as i8) as u8 }];
            v.extend(&x.to_le_bytes()[..k]);
            v
        }
    }
}
fn ent(x: i64) -> Vec<u8> { [b"i".to_vec(), n(x)].concat() }
fn sim(t: &str) -> Vec<u8> { [b":".to_vec(), n(t.len() as i64), t.as_bytes().to_vec()].concat() }
fn txt(t: &str) -> Vec<u8> { [b"\"".to_vec(), n(t.len() as i64), t.as_bytes().to_vec()].concat() }
fn bin(b: &[u8]) -> Vec<u8> { [b"\"".to_vec(), n(b.len() as i64), b.to_vec()].concat() }
fn lis(v: &[Vec<u8>]) -> Vec<u8> { [b"[".to_vec(), n(v.len() as i64), v.concat()].concat() }
fn map(v: &[(Vec<u8>, Vec<u8>)]) -> Vec<u8> { [b"{".to_vec(), n(v.len() as i64), v.iter().flat_map(|x| [x.0.clone(), x.1.clone()].concat()).collect()].concat() }
fn obj(c: &str, v: &[(&str, Vec<u8>)]) -> Vec<u8> {
    [b"o".to_vec(), sim(c), n(v.len() as i64), v.iter().flat_map(|x| [sim(&format!("@{}", x.0)), x.1.clone()].concat()).collect()].concat()
}
fn vol(v: Vec<u8>) -> Vec<u8> { [vec![4, 8], v].concat() }
fn orden(c: i64, h: i64, p: &[Vec<u8>]) -> Vec<u8> {
    obj("RPG::EventCommand", &[("indent", ent(h)), ("code", ent(c)), ("parameters", lis(p))])
}
fn mapa() -> Vec<u8> {
    let no = || b"F".to_vec();
    let cond = obj("RPG::Event::Page::Condition", &[("switch1_valid", b"T".to_vec()), ("switch1_id", ent(1)), ("variable_valid", no())]);
    let l = [
        orden(101, 0, &[txt("Hola,")]),
        orden(401, 0, &[txt("caminante.")]),
        orden(111, 0, &[ent(1), ent(2), ent(0), ent(300), ent(1)]),
        orden(121, 1, &[ent(1), ent(1), ent(1)]),
        orden(0, 1, &[]),
        orden(411, 0, &[]),
        orden(355, 1, &[txt("$scene = Scene_Menu.new")]),
        orden(655, 1, &[txt("p 1")]),
        orden(0, 1, &[]),
        orden(412, 0, &[]),
        orden(777, 0, &[ent(-5)]),
        orden(0, 0, &[]),
    ];
    let pag = obj("RPG::Event::Page", &[("condition", cond), ("trigger", ent(3)), ("list", lis(&l))]);
    let ev = obj("RPG::Event", &[("id", ent(7)), ("name", txt("Puerta")), ("x", ent(3)), ("y", ent(4)), ("pages", lis(&[pag]))]);
    let tabla = [&2u32.to_le_bytes()[..], &2u32.to_le_bytes(), &1u32.to_le_bytes(), &1u32.to_le_bytes(), &2u32.to_le_bytes(), &5i16.to_le_bytes(), &(-1i16).to_le_bytes()].concat();
    let tabla = [b"u".to_vec(), sim("Table"), n(tabla.len() as i64), tabla].concat();
    vol(obj("RPG::Map", &[("width", ent(2)), ("data", tabla), ("events", map(&[(ent(7), ev)]))]))
}
fn sistema() -> Vec<u8> {
    vol(obj("RPG::System", &[("switches", lis(&[b"0".to_vec(), txt("Llave")])), ("variables", lis(&[b"0".to_vec(), txt(""), txt("Pasos")]))]))
}
fn guiones() -> Vec<u8> {
    vol(lis(&[lis(&[ent(1), txt("Main"), bin(&zlib("puts 1\r\n# fin\r\n".as_bytes()))]), lis(&[ent(2), txt("../../fuera"), bin(&zlib(b"p 2"))]), lis(&[ent(3), txt("-----"), bin(&zlib(b""))])]))
}
const EVENTOS: &str = "Evento 7 «Puerta» en (3, 4)
  Página 1, se activa: sola, si interruptor[1 «Llave»]:
    Mostrar texto:
      | Hola,
      | caminante.
    Si variable[2 «Pasos»] >= 300:
      interruptor[1 «Llave»] = OFF
    Si no:
      Guion:
        | $scene = Scene_Menu.new
        | p 1
    Fin del si
    Orden 777, desconocida (-5)

";

#[test]
fn datos_y_guiones_de_ruby() {
    for (ext, ver) in [("rxdata", "XP"), ("rvdata", "VX"), ("rvdata2", "VX Ace")] {
        let v = || vec![(format!("Data/Map001.{ext}"), mapa()), (format!("Data/System.{ext}"), sistema()), (format!("Data/Scripts.{ext}"), guiones()), ("Graphics/a.png".into(), PNG.to_vec())];
        let d = &detectar(&Memoria::nueva(v()))[0];
        assert_eq!((d.motor, &*d.version), (Motor::RpgMaker, ver));
        let (s, i) = abre(v());
        assert_eq!(i.notas, Vec::<String>::new());
        assert_eq!(dato(&s, &format!("Data/Scripts.{ext}/000_Main.rb")), b"puts 1\n# fin\n");
        assert_eq!(dato(&s, &format!("Data/Scripts.{ext}/001_.._.._fuera.rb")), b"p 2");
        let t = texto(&s, &format!("Data/Map001.{ext}.eventos.txt"));
        // Desde VX el texto va en las líneas 401 y la orden 101 lleva la cara y la posición.
        let quiere = if ver == "XP" { EVENTOS.to_string() } else { EVENTOS.replace("Mostrar texto:\n      | Hola,", "Mostrar texto: (\"Hola,\")") };
        assert_eq!(t, quiere);
        let j: serde_json::Value = serde_json::from_slice(dato(&s, &format!("Data/Map001.{ext}.json"))).unwrap();
        assert_eq!(j["data"], serde_json::json!({"@clase": "Table", "dimensiones": 2, "x": 2, "y": 1, "z": 1, "datos": [5, -1]}));
        assert!(texto(&s, "recursos.csv").contains("Graphics/a.png,PNG"), "{}", texto(&s, "recursos.csv"));
    }
}
#[test]
fn numeros_y_enlaces_de_marshal() {
    let v: Vec<i64> = vec![0, 1, -1, 122, 123, -123, -124, 255, 256, -256, -257, 65535, 65536, 1 << 29, -(1 << 30)];
    let j = Marshal::leer(&vol(lis(&v.iter().map(|x| ent(*x)).collect::<Vec<_>>()))).unwrap().json().unwrap();
    assert_eq!(j, serde_json::json!(v));
    // [texto, el mismo texto, entero largo, real, símbolo repetido]
    let b = [&b"\x04\x08[\x0b"[..], b"I", &txt("ñ"), &n(1), b":\x06ET", b"@\x06", b"l-\x07\x00\x00\x01\x00", b"f\x081.5", b":\x07ab", b";\x06"].concat();
    assert_eq!(Marshal::leer(&b).unwrap().json().unwrap(), serde_json::json!(["ñ", "ñ", -65536, 1.5, "ab", "ab"]));
}
#[test]
fn marshal_hostil() {
    // Se contiene a sí misma.
    assert!(Marshal::leer(b"\x04\x08[\x06@\x00").unwrap().json().is_err());
    // Cada lista cita veinte veces la anterior.
    let mut b = b"\x04\x08[\x41".to_vec();
    b.extend(lis(&[]));
    for k in 1..60 {
        b.extend(lis(&vec![[b"@".to_vec(), n(k)].concat(); 20]));
    }
    let t = std::time::Instant::now();
    assert!(Marshal::leer(&b).unwrap().json().is_err());
    assert!(t.elapsed().as_secs() < 10);
    // Miles de niveles y una cuenta que no cabe.
    assert!(Marshal::leer(&[b"\x04\x08".to_vec(), b"[\x06".repeat(100_000)].concat()).is_err());
    assert!(Marshal::leer(b"\x04\x08[\x04\xff\xff\xff\x7f0").is_err());
    assert!(Marshal::leer(&[b"\x04\x08".to_vec(), b"I".repeat(1_000_000)].concat()).is_err());
}
fn mz() -> Vec<(String, Vec<u8>)> {
    let v: &[(&str, &[u8])] = &[
        ("www/js/rmmz_core.js", b"Utils.RPGMAKER_NAME = \"MZ\";\nUtils.RPGMAKER_VERSION = \"1.8.0\";\nfunction Utils() {}\n"),
        ("www/js/libs/pixi.js", b"function pixi() {}"),
        ("www/js/plugins/Saludo.js", b"// Complemento propio\n(() => {\n    const nombre = \"Saludo\";\n    console.log(nombre);\n})();\n"),
        ("www/js/plugins/Roto.js", b"function ( {"),
        ("www/data/System.json", br#"{"encryptionKey":"00112233445566778899aabbccddeeff","switches":["","Luz"],"variables":[""]}"#),
        ("www/data/CommonEvents.json", br#"[null,{"id":1,"name":"Inicio","switchId":1,"trigger":2,"list":[{"code":356,"indent":0,"parameters":["Saludo uno"]},{"code":357,"indent":0,"parameters":["Saludo","di","",{"a":"1"}]},{"code":117,"indent":0,"parameters":[1]},{"code":0,"indent":0,"parameters":[]}]}]"#),
        ("www/data/Map001.json", b"cifrado por el autor"),
        ("www/img/a.png_", b"RPGMV\0\0\0\0\x03\x01\0\0\0\0\0datos"),
    ];
    v.iter().map(|x| (x.0.to_string(), x.1.to_vec())).collect()
}
#[test]
fn juego_en_javascript() {
    let d = &detectar(&Memoria::nueva(mz()))[0];
    assert_eq!((d.motor, &*d.version, d.cifrado.len()), (Motor::RpgMaker, "MZ 1.8.0", 1));
    let (s, i) = abre(mz());
    assert_eq!(dato(&s, "www/js/plugins/Saludo.js"), mz()[2].1);
    assert_eq!(dato(&s, "www/js/plugins/Roto.js"), b"function ( {");
    assert_eq!(texto(&s, "www/data/CommonEvents.json.eventos.txt"), "Evento común 1 «Inicio», en paralelo, si interruptor[1 «Luz»]\n  Orden de complemento: Saludo uno\n  Orden de complemento: Saludo.di({\"a\":\"1\"})\n  Llamar al evento común 1 «Inicio»\n\n");
    // La clave no sale en ningún archivo ni se usa.
    assert!(s.iter().all(|x| !String::from_utf8_lossy(&x.datos).contains("00112233445566778899aabbccddeeff")));
    assert!(texto(&s, "www/recursos.csv").contains("a.png_,cifrado por el motor"));
    for t in ["cifrados por el motor", "clave de cifrado", "Map001.json: no es JSON", "Roto.js", "bibliotecas públicas"] {
        assert!(dice(&i, t), "falta «{t}»: {i:?}");
    }
}
#[test]
fn archivo_rgssad_se_dice_y_no_se_abre() {
    let (s, i) = abre(vec![("Game.rgss3a".into(), b"RGSSAD\0\x03datos".to_vec())]);
    assert!(s.is_empty() && dice(&i, "RGSSAD cifrado"));
}
#[test]
fn danados() {
    let mut z = mz();
    z.retain(|x| x.0.contains("data/") || x.0.contains("core"));
    machaca(&[("Data/Map001.rxdata", mapa()), ("Data/Scripts.rvdata2", guiones()), ("Data/System.rvdata", sistema())], 400);
    for k in 0..z.len() {
        let otros: Vec<_> = z.iter().enumerate().filter(|x| x.0 != k).map(|x| x.1.clone()).collect();
        machaca_con(&z[k].0, &z[k].1, &otros, 60);
    }
}
