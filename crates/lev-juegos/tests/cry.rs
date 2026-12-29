//! CryEngine: .pak, XML binario, mallas y texturas partidas.
use lev_juegos::{Extraido, Informe, Memoria, Motor, detectar, extraer};
#[path = "comun/cc.rs"]
mod cc;
#[path = "comun/cry.rs"]
mod cry;

fn abre(v: Vec<(&str, Vec<u8>)>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Memoria::nueva(v.into_iter().map(|(n, d)| (n.to_string(), d))), &mut |x| s.push(x));
    (s, i)
}
fn texto(v: &[Extraido], r: &str) -> String {
    String::from_utf8_lossy(&v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>())).datos).into_owned()
}
fn dice(i: &Informe, t: &str) -> bool {
    i.notas.iter().any(|n| n.contains(t))
}
const OBJ: &str = "o malla_1\nv 0 0 0\nv 1 0 0\nv 0 2.5 0\nvt 0 1\nvt 1 1\nvt 0 0.75\nf 1/1 2/2 3/3\n";
const XML: &str = "<?xml version=\"1.0\" encoding=\"utf-8\"?>\n<Luz Color=\"1 &lt; 2\">\n <Nota>hola</Nota>\n <Fin/>\n</Luz>\n";

#[test]
fn pak_con_guiones_xml_y_mallas() {
    let p = cry::pak(&[("Scripts/Entities/Puerta.lua", b"Puerta = {}\n", 0), ("Scripts/menu.lua", &cc::lua(), 0), ("Libs/luz.xml", &cry::xml(), 0), ("Objects/t.cgf", &cry::cgf(), 0)]);
    let v = vec![("Bin64/CrySystem.dll", b"MZ....".to_vec()), ("Game/GameData.pak", p)];
    let d = &detectar(&Memoria::nueva(v.iter().map(|x| (x.0.to_string(), x.1.clone()))))[0];
    assert_eq!(d.motor, Motor::CryEngine);
    let (s, i) = abre(v);
    assert_eq!(i.notas, Vec::<String>::new());
    assert_eq!(texto(&s, "Game/GameData.pak/Scripts/Entities/Puerta.lua"), "Puerta = {}\n");
    assert_eq!(texto(&s, "Game/GameData.pak/Scripts/menu.lua"), "-- Lua 5.1\nprint(\"hola\")\n");
    assert_eq!(texto(&s, "Game/GameData.pak/Libs/luz.xml.texto.xml"), XML);
    assert_eq!(texto(&s, "Game/GameData.pak/Objects/t.cgf.obj"), OBJ);
}
/// Un .pak que es un ZIP no basta para decir que es de CryEngine.
#[test]
fn zip_ajeno() {
    let p = cry::pak(&[("a.txt", b"a", 0)]);
    assert!(detectar(&Memoria::nueva([("datos.pak".to_string(), p.clone())])).is_empty());
    assert!(detectar(&Memoria::nueva([("datos.pak".to_string(), p), ("CrySystem.dll".to_string(), b"no es un programa".to_vec())])).is_empty());
}
#[test]
fn cifrado() {
    let v = vec![
        ("Game.cryproject", cry::PROYECTO.to_vec()),
        ("a.pak", cry::pak(&[("x.lua", b"0123456789abcdef", 12), ("y.txt", b"a la vista", 0)])),
        ("b.pak", (0..200u8).collect()),
    ];
    assert_eq!(&*detectar(&Memoria::nueva(v.iter().map(|x| (x.0.to_string(), x.1.clone()))))[0].version, "5.7");
    let (s, i) = abre(v);
    assert_eq!(texto(&s, "a.pak/y.txt"), "a la vista");
    assert!(!s.iter().any(|x| x.ruta.contains("x.lua")));
    assert!(dice(&i, "a.pak: 1 archivos cifrados por el motor") && dice(&i, "b.pak: no es un ZIP"), "{:?}", i.notas);
}
#[test]
fn textura_partida() {
    // 4×4 en BC1 con el nivel grande (rojo) aparte y los demás (azules) en la cabecera.
    let mut d = b"DDS \x7c\0\0\0".to_vec();
    for x in [0x2_1007u32, 4, 4, 8, 0, 3] { d.extend(x.to_le_bytes()) }
    d.resize(76, 0);
    for x in [32u32, 4] { d.extend(x.to_le_bytes()) }
    d.extend(b"DXT1");
    d.resize(128, 0);
    let bloque = |c: u16| [&c.to_le_bytes()[..], &c.to_le_bytes(), &[0; 4]].concat();
    d.extend([bloque(0x1f), bloque(0x1f)].concat());
    let (s, _) = abre(vec![("P.cryproject", cry::PROYECTO.to_vec()), ("t.dds", d), ("t.dds.1", bloque(0xf800))]);
    let p = image::load_from_memory(&s.iter().find(|x| x.ruta == "t.dds.abierto/textura.png").unwrap().datos).unwrap().into_rgba8();
    assert!(p.width() == 4 && p.pixels().all(|x| x.0 == [255, 0, 0, 255]));
}
/// Archivos de pocos MB que pedirían decenas de GB, y uno ancho pero correcto.
#[test]
fn xml_que_se_multiplica() {
    let (s, i) = abre(vec![("a.xml", cry::xml_hostil(1, 0, 60_000, 1 << 20))]);
    assert!(dice(&i, "XML demasiado grande") && !s.iter().any(|x| x.ruta.contains("texto")), "{:?}", i.notas);
    let (_, i) = abre(vec![("b.xml", cry::xml_hostil(60_000, 50_000, 0, 1))]);
    assert!(dice(&i, "nodos con varios padres"), "{:?}", i.notas);
    let mut b = cry::xml_hostil(60_001, 60_000, 0, 1);
    // Solo la raíz conserva los hijos.
    (1..60_001).for_each(|n| b[44 + n * 28 + 10..][..2].fill(0));
    let (s, _) = abre(vec![("c.xml", b)]);
    assert_eq!(texto(&s, "c.xml.texto.xml").lines().count(), 60_003);
}
#[test]
fn hostiles() {
    let base = [("a.xml", cry::xml()), ("b.cgf", cry::cgf()), ("c.pak", cry::pak(&[("a.xml", &cry::xml(), 0), ("../../b.cgf", &cry::cgf(), 0)]))];
    let mut n = 7u64;
    let mut azar = |t: usize| { n = n.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1); (n >> 33) as usize % t };
    for _ in 0..1500 {
        let mut v = base.to_vec();
        for (_, b) in &mut v {
            for _ in 0..1 + azar(4) {
                if b.len() < 10 { break }
                let i = 8 + azar(b.len() - 8);
                if azar(12) == 0 { b.truncate(i) } else { b[i] = [0, 1, 0x7f, 0xff, azar(256) as u8][azar(5)] }
            }
        }
        v.push(("P.cryproject", cry::PROYECTO.to_vec()));
        let (s, _) = abre(v);
        assert!(s.iter().all(|x| x.ruta.split('/').all(|p| p != ".." && !p.is_empty())));
        assert!(s.iter().map(|x| x.datos.len()).sum::<usize>() < 64 << 20);
    }
}
