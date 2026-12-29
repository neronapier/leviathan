//! GameMaker con archivos propios, ensamblados aquí mismo.
mod comun;
#[path = "comun/gm.rs"]
mod gm;
use comun::*;
use gm::{Codigo, juego};
use lev_juegos::{Memoria, Motor, detectar};

const ESCALON: Codigo = Codigo { nombre: "gml_Script_mover", texto: "
    push.v -1 argument0
    push.e 2
    conv.i.v
    mul.v.v
    pop.v.v -7 lado
    push.v -7 lado
    push.e 10
    cmp.v.i >
    bf no
    push.s alto
    conv.s.v
    ret
    no:
    push.v -7 lado
    ret
" };
const BUCLE: Codigo = Codigo { nombre: "gml_Object_oJugador_Step_0", texto: "
    push.e 0
    pop.v.e -1 pasos
    otra:
    push.v -1 pasos
    push.e 3
    cmp.v.i <
    bf fuera
    push.v -1 pasos
    push.e 1
    add.v.i
    pop.v.v -1 pasos
    push.s paso
    conv.s.v
    call 1 show_debug_message
    popz.v
    b otra
    fuera:
    push.e 5
    pushenv cierra
    abre:
    push.e 7
    pop.v.e -1 vida
    cierra:
    popenv abre
" };
#[test]
fn guiones_iguales_en_todas_las_versiones() {
    for v in [14, 15, 16, 17] {
        let b = juego(v, &[ESCALON, BUCLE], &[]);
        let d = &detectar(&Memoria::nueva([("sin_nombre".to_string(), b.clone())]))[0];
        assert_eq!(d.motor, Motor::GameMaker);
        let (s, i) = abre(vec![("juego.dat".into(), b)]);
        assert_eq!(i.notas, Vec::<String>::new(), "código {v}: {}", texto(&s, "juego.dat/codigo/guiones/mover.gml"));
        assert_eq!(texto(&s, "juego.dat/codigo/guiones/mover.gml"), include_str!("datos/mover.gml"), "código {v}");
        assert_eq!(texto(&s, "juego.dat/codigo/objetos/oJugador/Step_0.gml"), include_str!("datos/step.gml"), "código {v}");
    }
}
#[test]
fn textos_con_escapes_segun_la_version() {
    let c = Codigo { nombre: "gml_Script_barra", texto: "push.s a\\b\"c\nconv.s.v\nret" };
    for (v, t) in [(17, r#"return "a\\b\"c";"#), (16, r#"return 'a\b"c';"#)] {
        let (s, _) = abre(vec![("data.win".into(), juego(v, &[Codigo { ..c }], &[]))]);
        assert_eq!(texto(&s, "data.win/codigo/guiones/barra.gml").trim(), t);
    }
}
#[test]
fn lo_que_no_se_entiende_queda_comentado() {
    // Un salto al medio de otro bloque no sale de ningún GML.
    let raro = Codigo { nombre: "gml_Script_raro", texto: "
        push.v -1 a
        conv.v.b
        bf x
        push.v -1 b
        x:
        ret
    " };
    let (s, i) = abre(vec![("data.win".into(), juego(17, &[raro, ESCALON], &[]))]);
    assert!(dice(&i, "1 de 2 funciones de GML quedan en código intermedio"), "{:?}", i.notas);
    let t = texto(&s, "data.win/codigo/guiones/raro.gml");
    assert!(t.contains("push -1.b"), "{t}");
    assert!(!texto(&s, "data.win/codigo/guiones/mover.gml").contains("push"));
}
#[test]
fn expresiones_que_se_duplican_no_agotan_la_memoria() {
    let t = format!("push.v -1 a\n{}pop.v.v -1 a\n", "dup.v\nmul.v.v\n".repeat(200));
    let c = Codigo { nombre: "gml_Script_doble", texto: Box::leak(t.into_boxed_str()) };
    let hondo = format!("push.v -1 a\n{}pop.v.v -1 a\n", "push.v -1 a\nmul.v.v\n".repeat(50_000));
    let h = Codigo { nombre: "gml_Script_hondo", texto: Box::leak(hondo.into_boxed_str()) };
    let ifs = format!("{}{}", (0..3000).map(|i| format!("push.v -1 a\nconv.v.b\nbf m{i}\n")).collect::<String>(), (0..3000).rev().map(|i| format!("m{i}:\n")).collect::<String>());
    let f = Codigo { nombre: "gml_Script_ifs", texto: Box::leak(ifs.into_boxed_str()) };
    let t = std::time::Instant::now();
    let (s, i) = abre(vec![("data.win".into(), juego(17, &[c, h, f], &[]))]);
    assert!(t.elapsed().as_secs() < 10);
    assert!(s.iter().map(|x| x.datos.len()).sum::<usize>() < 32 << 20);
    assert!(dice(&i, "código intermedio"));
}
/// QOI de GameMaker de 4x2: un color completo, una repetición y una diferencia.
fn qoi() -> Vec<u8> {
    let d = [0xff, 10, 20, 30, 255, 0x42, 0x80 | 0b01_00_11, 0x40 | 2];
    [b"fioq".to_vec(), vec![4, 0, 2, 0], (d.len() as u32).to_le_bytes().to_vec(), d.to_vec()].concat()
}
#[test]
fn hojas_y_sonidos() {
    use std::io::Write;
    let mut z = bzip2::write::BzEncoder::new(vec![], Default::default());
    z.write_all(&qoi()).unwrap();
    let bz = z.finish().unwrap();
    let base = juego(17, &[ESCALON], &[]);
    let u = |v: &[u32]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    // Una hoja QOI, otra comprimida con BZip2 y un PNG.
    let p = base.len() as u32 + 8;
    let a = p + 4 + 12 + 24;
    let zq = [b"2zoq".to_vec(), vec![4, 0, 2, 0], bz].concat();
    let (b, c) = (a + qoi().len() as u32, a + (qoi().len() + zq.len()) as u32);
    let txtr = [u(&[3, p + 16, p + 24, p + 32, 0, a, 0, b, 0, c]), qoi(), zq, PNG.to_vec()].concat();
    let v = juego(17, &[ESCALON], &[(b"TXTR", txtr)]);
    let (s, i) = abre(vec![("data.win".into(), v)]);
    assert_eq!(i.notas, Vec::<String>::new());
    assert_eq!(dato(&s, "data.win/texturas/2.png"), PNG);
    assert_eq!(dato(&s, "data.win/texturas/0.png"), dato(&s, "data.win/texturas/1.png"));
    let x = image::load_from_memory(dato(&s, "data.win/texturas/0.png")).unwrap().into_rgba8();
    assert_eq!((x.width(), x.height()), (4, 2));
    assert_eq!((x.get_pixel(3, 0).0, x.get_pixel(0, 1).0, x.get_pixel(3, 1).0), ([10, 20, 30, 255], [11, 20, 29, 255], [11, 20, 29, 255]));
}
#[test]
fn danados() {
    machaca(&[("data.win", juego(17, &[ESCALON, BUCLE], &[])), ("game.unx", juego(14, &[ESCALON, BUCLE], &[]))], 1500);
}
