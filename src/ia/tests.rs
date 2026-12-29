use super::*;

#[test]
fn solo_vale_lo_que_es_un_nombre_y_dice_algo() {
    for n in ["buscar_cuenta", "find_account", "i", "crc", "bufLen2", "next", "read_line", "string_length"] { assert!(sirve(n), "{n}") }
    for n in ["", "unknown", "param_1", "v3", "var2", "value", "while", "main", "printf", "a b", "a;b", "x\u{202e}y", "año", "fun_1210", "campo_8", "1a", "tmp_1", "system(\"rm\")", "unknown_field", "pointer_to_structure_2", "result3", "fieldValue", "first_param", "estructura_del_dato", "calculate_value", "field_bc", "field_eight", "initialize_structure"] { assert!(!sirve(n), "{n}") }
    assert!(!sirve(&"a".repeat(49)));
}

#[test]
fn un_texto_no_sale_de_su_linea() {
    let t = una_linea("suma*/ int x; /* a\n// b\\\n??/\u{202e}c\u{1b}[31m", 200);
    assert!(!t.contains("*/") && !t.contains("/*") && !t.contains('\\') && !t.contains("??/") && !t.contains(['\n', '\u{202e}', '\u{1b}']), "{t}");
    assert_eq!(una_linea("uno dos tres", 8), "uno dos…");
    assert_eq!(resumen("unknown"), None);
    assert_eq!(resumen("**La función `fun_1210` copia ***/ una cadena.** ** *").as_deref(), Some("Copia * / una cadena. *"));
    assert_eq!(resumen("La función `fun_1210` busca una cuenta.").as_deref(), Some("Busca una cuenta."));
}

fn encargo_de(pide: &[(&str, &str)]) -> Encargo {
    Encargo { minimo: 0.5, motivos: true, pide: pide.iter().map(|x| (x.0.into(), x.1.into())).collect(), usados: ["total".to_string()].into(), codigo: "int f() {}\n".into(), ..Default::default() }
}
fn r(t: &str, c: f32) -> Relleno { Relleno { texto: t.into(), confianza: c } }

#[test]
fn de_lo_contestado_solo_queda_lo_seguro() {
    let e = encargo_de(&[("r", ""), ("f", "fun_1"), ("v@param_1", "param_1"), ("v@param_2", "param_2"), ("v@v3", "v3"), ("v@v4", "v4"), ("t@1:1+8", "estructura_1.campo_8")]);
    let v = [r("Suma los importes de la lista.", 0.9), r("add_all", 0.8), r("list", 0.6), r("list", 0.7), r("total", 0.99), r("count", 0.49), r("total", f32::NAN), r("lo dice\nel código", 0.9)];
    let d = e.leer("m", &v);
    let q: Vec<(&str, &str)> = d.propuestas.iter().map(|p| (&p.de[..], &p.texto[..])).collect();
    assert_eq!(q, [("r", "Suma los importes de la lista."), ("f", "add_all"), ("v@param_2", "list")]);
    assert_eq!(d.propuestas[1].motivo, "lo dice el código");
    // Con menos respuestas que preguntas no se inventa nada.
    assert_eq!(e.leer("m", &v[..2]).propuestas.len(), 2);
}

#[test]
fn la_pregunta_tiene_un_hueco_por_nombre_y_otro_por_motivo() {
    let e = encargo_de(&[("r", ""), ("f", "fun_1"), ("t@1:1+8", "estructura_1.campo_8")]);
    let p = e.peticion(7, &HashMap::new());
    assert_eq!(p.huecos.iter().map(|h| h.clase).collect::<Vec<_>>(), ["texto", "nombre", "nombre", "texto", "texto"]);
    assert_eq!(p.huecos[2].antes, "\nEnglish name of field campo_8 of struct estructura_1:");
    assert_eq!((p.huecos[4].si, p.huecos[4].de, p.id), (0.5, Some(2), 7));
}

#[test]
fn lo_rechazado_no_vuelve_y_un_campo_se_responde_una_vez() {
    let p = |de: &str, t: &str, c| Propuesta { de: de.into(), texto: t.into(), confianza: c, ..Default::default() };
    let de = |v: Vec<Propuesta>| DeFuncion { propuestas: v, ..Default::default() };
    let mut ps = Propuestas::default();
    ps.poner("h", 1, de(vec![p("f", "sumar", 0.9), p("t@1:1+8", "saldo", 0.6)]));
    ps.poner("h", 2, de(vec![p("t@1:1+8", "importe", 0.8)]));
    let campos: Vec<(u64, String)> = ps.pendientes("h").into_iter().filter(|x| x.2.de.starts_with("t@")).map(|x| (x.0, x.2.texto.clone())).collect();
    assert_eq!(campos, [(2, "importe".into())]);
    ps.responder("h", 2, "t@1:1+8", Estado::Aceptada);
    ps.responder("h", 1, "f", Estado::Rechazada);
    assert!(ps.pendientes("h").is_empty());
    ps.poner("h", 1, de(vec![p("f", "sumar", 0.9)]));
    assert!(ps.pendientes("h").is_empty(), "ya se rechazó");
    ps.poner("h", 1, de(vec![p("f", "acumular", 0.9)]));
    assert_eq!(ps.pendientes("h").len(), 1);
}

#[test]
fn los_nombres_que_pone_leviathan() {
    for n in ["param_1", "v12", "r3"] { assert!(automatico(n), "{n}") }
    for n in ["i", "param_n", "cuenta1", "registro_0", "v", ""] { assert!(!automatico(n), "{n}") }
}

#[test]
fn no_sale_lo_que_desmiente_el_codigo_ni_un_nombre_para_dos_funciones() {
    let p = |de: &str, t: &str, contradice: &str| Propuesta { de: de.into(), texto: t.into(), contradice: contradice.into(), ..Default::default() };
    let mut ps = Propuestas::default();
    ps.poner("h", 1, DeFuncion { propuestas: vec![p("f", "abrir_cuenta", ""), p("v@v1", "total", "")], ..Default::default() });
    ps.poner("h", 2, DeFuncion { propuestas: vec![p("f", "abrir_cuenta", ""), p("v@v1", "total", "es_puntero: ")], ..Default::default() });
    ps.poner("h", 3, DeFuncion { propuestas: vec![p("f", "cerrar_cuenta", "")], ..Default::default() });
    let v: Vec<_> = ps.pendientes("h").into_iter().map(|x| (x.0, x.2.texto.clone())).collect();
    assert_eq!(v, [(1, "total".to_string()), (3, "cerrar_cuenta".to_string())]);
}
