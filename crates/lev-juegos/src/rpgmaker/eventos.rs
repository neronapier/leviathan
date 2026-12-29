//! Órdenes de los eventos de RPG Maker en texto legible. Todas las versiones guardan lo mismo:
//! código, sangría y parámetros. Lo que no se conoce se muestra con su código y sus parámetros tal cual.
use serde_json::Value;
use std::fmt::Write;

/// Nombres que el juego da a sus interruptores, variables y eventos comunes.
#[derive(Default)]
pub struct Nombres {
    pub interruptores: Vec<String>,
    pub variables: Vec<String>,
    pub comunes: Vec<String>,
    /// RPG Maker XP numera varias órdenes de otra manera.
    pub xp: bool,
}
fn lista(v: Option<&Value>) -> Vec<String> {
    v.and_then(Value::as_array).map_or(vec![], |v| v.iter().map(|x| x.as_str().unwrap_or("").to_string()).collect())
}
impl Nombres {
    pub fn del_sistema(s: &Value, xp: bool) -> Self {
        Nombres { interruptores: lista(s.get("switches")), variables: lista(s.get("variables")), comunes: vec![], xp }
    }
    fn uno(v: &[String], clase: &str, n: i64) -> String {
        match usize::try_from(n).ok().and_then(|i| v.get(i)).filter(|t| !t.is_empty()) {
            Some(t) => format!("{clase}[{n} «{t}»]"),
            None => format!("{clase}[{n}]"),
        }
    }
    fn interruptor(&self, n: i64) -> String {
        Self::uno(&self.interruptores, "interruptor", n)
    }
    fn variable(&self, n: i64) -> String {
        Self::uno(&self.variables, "variable", n)
    }
    fn tramo(&self, f: fn(&Self, i64) -> String, a: i64, b: i64) -> String {
        if a == b { f(self, a) } else { format!("{} a {}", f(self, a), f(self, b)) }
    }
}
fn num(p: &[Value], i: usize) -> Option<i64> {
    p.get(i)?.as_i64()
}
fn tex(p: &[Value], i: usize) -> Option<&str> {
    p.get(i)?.as_str()
}
fn crudo(p: &[Value]) -> String {
    p.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}
fn on(n: i64) -> &'static str {
    if n == 0 { "ON" } else { "OFF" }
}
/// Condición de una bifurcación; `None` si su forma no es la conocida.
fn condicion(p: &[Value], n: &Nombres) -> Option<String> {
    const OPS: [&str; 6] = ["==", ">=", "<=", ">", "<", "!="];
    let i = |k| num(p, k);
    Some(match i(0)? {
        0 => format!("{} == {}", n.interruptor(i(1)?), on(i(2)?)),
        1 => format!("{} {} {}", n.variable(i(1)?), OPS.get(usize::try_from(i(4)?).ok()?)?, if i(2)? == 0 { p.get(3)?.to_string() } else { n.variable(i(3)?) }),
        2 => format!("interruptor propio {} == {}", tex(p, 1)?, on(i(2)?)),
        3 => format!("cronómetro {} {} s", if i(2)? == 0 { ">=" } else { "<=" }, i(1)?),
        7 => format!("dinero {} {}", [">=", "<=", "<"].get(usize::try_from(i(2)?).ok()?)?, i(1)?),
        12 => format!("guion: {}", tex(p, 1)?),
        _ => return None,
    })
}
fn asignacion(p: &[Value], n: &Nombres) -> Option<String> {
    let i = |k| num(p, k);
    let op = ["=", "+=", "-=", "*=", "/=", "%="].get(usize::try_from(i(2)?).ok()?)?;
    let valor = match i(3)? {
        0 => p.get(4)?.to_string(),
        1 => n.variable(i(4)?),
        2 => format!("azar entre {} y {}", i(4)?, i(5)?),
        4 if tex(p, 4).is_some() => format!("guion: {}", tex(p, 4)?),
        t => format!("dato del juego de clase {t} ({})", crudo(p.get(4..)?)),
    };
    Some(format!("{} {op} {valor}", n.tramo(Nombres::variable, i(0)?, i(1)?)))
}
fn nombre(c: i64, xp: bool) -> Option<&'static str> {
    if xp {
        // Solo lo que cambia respecto a las versiones posteriores.
        let t = match c {
            104 => "Cambiar opciones del texto", 105 => "Leer botón", 106 => "Esperar", 131 => "Cambiar aspecto de las ventanas",
            202 => "Colocar evento", 203 => "Desplazar mapa", 204 => "Cambiar ajustes del mapa", 205 => "Cambiar tono de la niebla",
            206 => "Cambiar opacidad de la niebla", 207 => "Mostrar animación", 208 => "Cambiar transparencia", 209 => "Mover",
            210 => "Esperar al movimiento", 116 => "Borrar evento", 221 => "Preparar transición", 222 => "Ejecutar transición",
            247 => "Memorizar BGM y BGS", 248 => "Restaurar BGM y BGS", 322 => "Cambiar imagen del personaje", 338 => "Hacer daño",
            _ => "",
        };
        if !t.is_empty() {
            return Some(t);
        }
        if matches!(c, 137..=140 | 211..=217 | 230 | 243 | 244 | 261 | 281..=285 | 323..=326 | 342 | 356 | 357) {
            return None;
        }
    }
    Some(match c {
        103 => "Leer número", 104 => "Elegir objeto", 115 => "Terminar evento", 124 => "Cronómetro", 126 => "Cambiar objetos", 127 => "Cambiar armas",
        128 => "Cambiar armaduras", 129 => "Cambiar grupo", 132 => "Cambiar BGM de combate", 133 => "Cambiar ME de victoria", 134 => "Permitir guardar",
        135 => "Permitir menú", 136 => "Permitir encuentros", 137 => "Permitir formación", 138 => "Cambiar color de las ventanas", 139 => "Cambiar ME de derrota",
        140 => "Cambiar BGM del vehículo", 201 => "Trasladar al jugador", 202 => "Colocar vehículo", 203 => "Colocar evento", 204 => "Desplazar mapa", 205 => "Mover",
        206 => "Subir o bajar del vehículo", 211 => "Cambiar transparencia", 212 => "Mostrar animación", 213 => "Mostrar globo", 214 => "Borrar evento",
        216 => "Mostrar seguidores", 217 => "Reunir seguidores", 221 => "Fundido a negro", 222 => "Fundido desde negro", 223 => "Teñir pantalla", 224 => "Destello",
        225 => "Temblor", 230 => "Esperar", 231 => "Mostrar imagen", 232 => "Mover imagen", 233 => "Girar imagen", 234 => "Teñir imagen", 235 => "Borrar imagen",
        236 => "Cambiar clima", 241 => "Tocar BGM", 242 => "Apagar BGM", 243 => "Guardar BGM", 244 => "Reanudar BGM", 245 => "Tocar BGS", 246 => "Apagar BGS",
        249 => "Tocar ME", 250 => "Tocar SE", 251 => "Parar SE", 261 => "Reproducir vídeo", 281 => "Mostrar nombre del mapa", 282 => "Cambiar conjunto de casillas",
        283 => "Cambiar fondo de combate", 284 => "Cambiar panorama", 285 => "Leer dato del mapa", 301 => "Combate", 302 => "Tienda", 303 => "Pedir nombre",
        311 => "Cambiar HP", 312 => "Cambiar MP", 313 => "Cambiar estado", 314 => "Curar del todo", 315 => "Cambiar EXP", 316 => "Cambiar nivel",
        317 => "Cambiar parámetro", 318 => "Cambiar habilidad", 319 => "Cambiar equipo", 320 => "Cambiar nombre", 321 => "Cambiar clase", 322 => "Cambiar imágenes del personaje",
        323 => "Cambiar imagen del vehículo", 324 => "Cambiar apodo", 325 => "Cambiar perfil", 326 => "Cambiar TP", 331 => "Cambiar HP del enemigo",
        332 => "Cambiar MP del enemigo", 333 => "Cambiar estado del enemigo", 334 => "Curar al enemigo", 335 => "Aparece enemigo", 336 => "Transformar enemigo",
        337 => "Mostrar animación de combate", 339 => "Forzar acción", 340 => "Interrumpir combate", 342 => "Cambiar TP del enemigo", 351 => "Abrir menú",
        352 => "Abrir pantalla de guardar", 353 => "Fin del juego", 354 => "Volver al título", 605 => "Artículo de la tienda",
        _ => return None,
    })
}
fn paso(c: i64) -> &'static str {
    const N: [&str; 46] = ["fin", "abajo", "izquierda", "derecha", "arriba", "abajo-izquierda", "abajo-derecha", "arriba-izquierda", "arriba-derecha", "al azar",
        "hacia el jugador", "alejarse del jugador", "un paso adelante", "un paso atrás", "saltar", "esperar", "mirar abajo", "mirar a la izquierda", "mirar a la derecha",
        "mirar arriba", "girar 90° a la derecha", "girar 90° a la izquierda", "girar 180°", "girar 90° a un lado", "girar al azar", "mirar al jugador", "dar la espalda",
        "interruptor ON", "interruptor OFF", "velocidad", "frecuencia", "animación al andar ON", "animación al andar OFF", "animación parado ON", "animación parado OFF",
        "dirección fija ON", "dirección fija OFF", "atravesar ON", "atravesar OFF", "transparente o encima ON", "transparente o encima OFF", "imagen", "opacidad", "mezcla", "SE", "guion"];
    usize::try_from(c).ok().and_then(|c| N.get(c)).copied().unwrap_or("paso desconocido")
}
fn ruta(r: &Value) -> Option<String> {
    let v = r.get("list")?.as_array()?;
    let p: Vec<_> = v.iter().filter_map(|x| {
        let c = x.get("code")?.as_i64()?;
        let p = x.get("parameters").and_then(Value::as_array).map_or(&[][..], |v| v);
        Some(if c == 0 { return None } else if (0..46).contains(&c) { format!("{}{}", paso(c), if p.is_empty() { String::new() } else { format!("({})", crudo(p)) }) } else { format!("paso {c}({})", crudo(p)) })
    }).collect();
    let m = |k: &str, t| r.get(k).and_then(Value::as_bool).unwrap_or(false).then_some(t);
    let q: Vec<_> = [m("repeat", "se repite"), m("skippable", "salta si no puede"), m("wait", "espera al final")].into_iter().flatten().collect();
    Some(format!("{}{}", p.join("; "), if q.is_empty() { String::new() } else { format!(" [{}]", q.join(", ")) }))
}

/// Lista de órdenes, una por línea, con su sangría.
pub fn ordenes(v: &Value, base: usize, n: &Nombres, o: &mut String) {
    for x in v.as_array().map_or(&[][..], |v| v) {
        let c = x.get("code").and_then(Value::as_i64).unwrap_or(-1);
        let h = x.get("indent").and_then(Value::as_u64).unwrap_or(0).min(40) as usize + base;
        let vacio = vec![];
        let p = x.get("parameters").and_then(Value::as_array).unwrap_or(&vacio);
        let i = |k| num(p, k);
        let linea = |t: &str| format!("| {}", t.replace('\r', "").replace('\n', &format!("\n{}| ", "  ".repeat(h + 1))));
        let comun = |k: i64| usize::try_from(k).ok().and_then(|k| n.comunes.get(k)).map_or(String::new(), |t| format!(" «{t}»"));
        let t = match c {
            // Cierre de cada bloque.
            0 => continue,
            // Repiten en texto lo que la orden anterior ya guarda como datos.
            505 | 509 | 657 => continue,
            101 => {
                let mut t = "Mostrar texto:".to_string();
                match (n.xp, tex(p, 0)) {
                    (true, Some(x)) => _ = write!(t, "\n{}{}", "  ".repeat(h + 1), linea(x)),
                    _ => _ = write!(t, " ({})", crudo(p)),
                }
                Some(t)
            }
            401 | 405 | 408 | 655 => tex(p, 0).map(|t| format!("  {}", linea(t))),
            105 if !n.xp => Some(format!("Mostrar texto deslizante: ({})", crudo(p))),
            102 => Some(format!("Mostrar opciones: {}", crudo(p))),
            402 => Some(format!("Si elige {}:", crudo(p))),
            403 => Some("Si cancela:".into()),
            404 => Some("Fin de las opciones".into()),
            108 => tex(p, 0).map(|t| format!("Comentario:\n{}{}", "  ".repeat(h + 1), linea(t))),
            109 => Some(format!("Saltar ({})", crudo(p))),
            111 => Some(format!("Si {}:", condicion(p, n).unwrap_or_else(|| {
                let t = i(0).and_then(|k| usize::try_from(k).ok()).and_then(|k| ["", "", "", "", "personaje", "enemigo", "figura", "", "objeto", "arma", "armadura", "botón", "", "vehículo"].get(k).copied()).filter(|t| !t.is_empty()).unwrap_or("condición");
                format!("{t}({})", crudo(p))
            }))),
            411 => Some("Si no:".into()),
            412 => Some("Fin del si".into()),
            112 => Some("Repetir:".into()),
            413 => Some("Fin de repetir".into()),
            113 => Some("Salir del bucle".into()),
            117 => i(0).map(|k| format!("Llamar al evento común {k}{}", comun(k))),
            118 => tex(p, 0).map(|t| format!("Etiqueta «{t}»")),
            119 => tex(p, 0).map(|t| format!("Ir a la etiqueta «{t}»")),
            121 => (|| Some(format!("{} = {}", n.tramo(Nombres::interruptor, i(0)?, i(1)?), on(i(2)?))))(),
            122 => asignacion(p, n),
            123 => (|| Some(format!("interruptor propio {} = {}", tex(p, 0)?, on(i(1)?))))(),
            125 => (|| Some(format!("dinero {} {}", if i(0)? == 0 { "+=" } else { "-=" }, if i(1)? == 0 { i(2)?.to_string() } else { n.variable(i(2)?) })))(),
            205 | 209 if (c == 209) == n.xp => (|| Some(format!("Mover ({}): {}", match i(0)? { -1 => "jugador".into(), 0 => "este evento".into(), k => format!("evento {k}") }, ruta(p.get(1)?)?)))(),
            355 => tex(p, 0).map(|t| format!("Guion:\n{}{}", "  ".repeat(h + 1), linea(t))),
            356 => tex(p, 0).map(|t| format!("Orden de complemento: {t}")),
            357 => (|| Some(format!("Orden de complemento: {}.{}({})", tex(p, 0)?, tex(p, 1)?, p.get(3)?)))(),
            601 => Some("Si gana:".into()),
            602 => Some("Si huye:".into()),
            603 => Some("Si pierde:".into()),
            604 => Some("Fin del combate".into()),
            _ => None,
        };
        let t = t.unwrap_or_else(|| match nombre(c, n.xp) {
            Some(t) if p.is_empty() => t.into(),
            Some(t) => format!("{t} ({})", crudo(p)),
            None => format!("Orden {c}, desconocida ({})", crudo(p)),
        });
        _ = writeln!(o, "{}{t}", "  ".repeat(h));
    }
}
/// Condiciones de una página que están en uso.
fn condiciones(c: &Value, n: &Nombres) -> String {
    let g = |a: &str, b: &str| c.get(a).or_else(|| c.get(b));
    let si = |a: &str, b: &str| g(a, b).and_then(Value::as_bool).unwrap_or(false);
    let e = |a: &str, b: &str| g(a, b).and_then(Value::as_i64).unwrap_or(0);
    let mut v = vec![];
    if si("switch1_valid", "switch1Valid") { v.push(n.interruptor(e("switch1_id", "switch1Id"))) }
    if si("switch2_valid", "switch2Valid") { v.push(n.interruptor(e("switch2_id", "switch2Id"))) }
    if si("variable_valid", "variableValid") { v.push(format!("{} >= {}", n.variable(e("variable_id", "variableId")), e("variable_value", "variableValue"))) }
    if si("self_switch_valid", "selfSwitchValid") { v.push(format!("interruptor propio {}", g("self_switch_ch", "selfSwitchCh").and_then(Value::as_str).unwrap_or("?"))) }
    if si("item_valid", "itemValid") { v.push(format!("tiene el objeto {}", e("item_id", "itemId"))) }
    if si("actor_valid", "actorValid") { v.push(format!("está el personaje {}", e("actor_id", "actorId"))) }
    if si("turn_valid", "turnValid") { v.push(format!("turno {} + {}·X", e("turn_a", "turnA"), e("turn_b", "turnB"))) }
    if si("enemy_valid", "enemyValid") { v.push(format!("HP del enemigo {} <= {} %", e("enemy_index", "enemyIndex"), e("enemy_hp", "enemyHp"))) }
    if si("turn_ending", "turnEnding") { v.push("al acabar el turno".into()) }
    v.join(" y ")
}
fn paginas(v: &Value, n: &Nombres, o: &mut String) {
    for (k, p) in v.as_array().map_or(&[][..], |v| v).iter().enumerate() {
        _ = write!(o, "  Página {}", k + 1);
        if let Some(t) = p.get("trigger").and_then(Value::as_u64) {
            _ = write!(o, ", se activa: {}", ["al pulsar el botón", "al tocarlo el jugador", "al tocar al jugador", "sola", "en paralelo"].get(t as usize).unwrap_or(&"de otra manera"));
        }
        let c = p.get("condition").or(p.get("conditions")).map_or(String::new(), |c| condiciones(c, n));
        _ = writeln!(o, "{}", if c.is_empty() { ":".into() } else { format!(", si {c}:") });
        ordenes(p.get("list").unwrap_or(&Value::Null), 2, n, o);
    }
}
fn campo<'a>(x: &'a Value, k: &str) -> &'a str {
    x.get(k).and_then(Value::as_str).unwrap_or("")
}
/// Eventos de un mapa, eventos comunes o tropas. `None` si el archivo no es de ninguna de esas clases.
pub fn texto(v: &Value, n: &Nombres) -> Option<String> {
    let mut o = String::new();
    if let Some(e) = v.get("events") {
        let e: Vec<&Value> = match e {
            Value::Object(m) => {
                let mut v: Vec<_> = m.iter().collect();
                v.sort_by_key(|x| x.0.parse::<u64>().unwrap_or(u64::MAX));
                v.into_iter().map(|x| x.1).collect()
            }
            Value::Array(v) => v.iter().collect(),
            _ => return None,
        };
        for x in e.into_iter().filter(|x| x.get("pages").is_some()) {
            let c = |k| x.get(k).and_then(Value::as_i64).unwrap_or(0);
            _ = writeln!(o, "Evento {} «{}» en ({}, {})", c("id"), campo(x, "name"), c("x"), c("y"));
            paginas(&x["pages"], n, &mut o);
            o.push('\n');
        }
        return Some(o);
    }
    let l = v.as_array()?;
    let mut hay = false;
    for x in l.iter().filter(|x| x.is_object()) {
        let id = x.get("id").and_then(Value::as_i64).unwrap_or(0);
        if let Some(p) = x.get("pages") {
            hay = true;
            _ = writeln!(o, "Tropa {id} «{}»", campo(x, "name"));
            paginas(p, n, &mut o);
        } else if let (Some(p), Some(t)) = (x.get("list").filter(|l| l.is_array()), x.get("trigger")) {
            hay = true;
            if p.as_array().is_some_and(|p| p.len() < 2) && campo(x, "name").is_empty() {
                continue;
            }
            let s = x.get("switch_id").or(x.get("switchId")).and_then(Value::as_i64).unwrap_or(0);
            _ = writeln!(o, "Evento común {id} «{}»{}", campo(x, "name"), match t.as_u64() { Some(1) => format!(", solo, si {}", n.interruptor(s)), Some(2) => format!(", en paralelo, si {}", n.interruptor(s)), _ => String::new() });
            ordenes(p, 1, n, &mut o);
        } else {
            continue;
        }
        o.push('\n');
    }
    hay.then_some(o)
}
