//! De las instrucciones de Ignition a la representación intermedia común.
//!
//! El contexto de cierres se sigue mientras se baja, así que cada casilla se resuelve aquí mismo y con su nombre.
use super::funciones::{Ambito as Info, Archivo, Codigo, Funcion, Instr, ambito};
use super::memoria::{Memoria, Val};
use super::patrones::{Casado, casa};
use crate::nucleo::ast::*;
use crate::nucleo::ir::*;
use rustc_hash::FxHashMap;
use std::rc::Rc;
use std::sync::Arc;

const ACC: Var = 1 << 28;
/// Valor que se entrega en un `yield` o se espera en un `await`.
const CEDE: Var = ACC + 1;
/// Escrituras en `this`: solo las hace `super()`.
const ESTE: Var = ACC + 2;
/// Clave en curso de cada `for…in`.
const CLAVE: Var = 1 << 26;
/// Casillas que ningún cierre usa.
const SUELTA: Var = 1 << 27;
const PARAM: Var = 1 << 20;

/// Marcas que han de desaparecer antes de escribir.
pub const FN: Ex = Ex::Interna("%fn");
pub const SUPER: Ex = Ex::Interna("%super");
pub const CAMPOS: Ex = Ex::Interna("%campos");

pub struct Bajada {
    pub cuerpo: Cuerpo,
    /// Descripción de cada ámbito que crea la función.
    pub nombres: Nombres,
    pub alias: FxHashMap<(u32, u32), u32>,
}

/// Nombres de las casillas de los ámbitos que ve una función.
#[derive(Clone)]
pub struct Nombres { pub locales: Vec<Rc<Info>>, pub padres: Vec<Rc<Info>> }

impl Nombres {
    pub fn info(&self, a: Ambito) -> Option<&Rc<Info>> { match a { Ambito::Local(n) => self.locales.get(n as usize), Ambito::Padre(n) => self.padres.get(n as usize), Ambito::Ninguno => None } }
    pub fn nombre(&self, a: Ambito, s: u32) -> Option<String> {
        let i = self.info(a)?;
        if let Some(x) = i.nombres.iter().find(|x| x.0 == s) { return Some(String::from_utf16_lossy(&x.1)) }
        self.propio(a, s)
    }
    /// Casilla con la propia función, para llamarse por su nombre.
    pub fn propio(&self, a: Ambito, s: u32) -> Option<String> {
        match &self.info(a)?.funcion { Some((Some(n), "CONTEXT", k)) if *k == s as i32 && !n.is_empty() => Some(String::from_utf16_lossy(n)), _ => None }
    }
    pub fn de_clase(&self, a: Ambito) -> bool { self.info(a).is_some_and(|i| i.tipo == "CLASS_SCOPE") }
}

/// Lo que se sabe al empezar cada bloque.
#[derive(Clone)]
struct Estado { ctx: Ambito, regs: FxHashMap<i32, Ambito>, acc: Option<Ambito> }

enum Plantilla {
    Abre { o: i32, it: i32, n: i32, d: Option<i32>, asinc: bool },
    /// Paso de un recorrido: valor, y salida cuando se acaba.
    Paso { it: i32, v: Option<i32>, sale: u32, asinc: bool },
    /// Elemento de una desestructuración; `Some`, a dónde ir si no es `undefined`.
    Toma { it: i32, si: Option<u32>, usa: bool },
    Cierra { it: i32, asinc: bool },
    /// `[...x]` a partir de una posición.
    Expande { o: i32, m: i32, i: i32 },
    Resto { it: i32, m: i32 },
    Delega { o: i32, v: i32 },
    Tabla { x: i32, t: i32 },
}

struct Hallada { que: Plantilla, copias: Vec<(i32, i32)>, tras: Vec<(i32, i32)>, sigue: u32, hasta: usize }

struct B<'a> {
    ar: &'a Archivo,
    f: &'a Funcion,
    c: &'a Codigo,
    ambitos: Vec<Ex>,
    nom: Nombres,
    alias: FxHashMap<(u32, u32), u32>,
    /// Qué se reanuda en cada posición: `true` si es un `await`, `None` si es el arranque.
    reanuda: FxHashMap<u32, Option<bool>>,
}

fn lista(i: &Instr, k: usize) -> Result<Vec<i32>, String> {
    let n = i.a[k + 1];
    if !(0..=1 << 16).contains(&n) { return Err("lista de registros imposible".into()) }
    Ok((0..n).map(|j| i.a[k].wrapping_sub(j)).collect())
}

pub fn generadora(c: &str) -> bool { c.contains("Generator") }

/// Alternativas de cada plantilla, según la versión.
const ABRE: &[&str] = &[
    "GetIterator o _ _;JumpIfJSReceiver @a;CallRuntime %ThrowSymbolIteratorInvalid _ _;a> Star it;GetNamedProperty it 'next _;Star n",
    "GetIterator o _ _;Star it;GetNamedProperty it 'next _;Star n",
];
const ABRE_ASINC: &[&str] = &[
    "GetNamedProperty o :async_iterator_symbol _;JumpIfUndefinedOrNull @a;Star f;CallProperty0 f _ _;JumpIfJSReceiver @b;CallRuntime %ThrowSymbolAsyncIteratorInvalid _ _;a> GetNamedProperty _ :iterator_symbol _;Star f;CallProperty0 f _ _;Star f;InvokeIntrinsic %CreateAsyncFromSyncIterator f _;b> Star it;GetNamedProperty it 'next _;Star n",
    "GetNamedProperty o :async_iterator_symbol _;JumpIfUndefinedOrNull @a;Star f;CallProperty0 f _ _;JumpIfJSReceiver @b;CallRuntime %ThrowSymbolAsyncIteratorInvalid _ _;a> GetNamedProperty _ :iterator_symbol _;Star f;CallProperty0 f _ _;JumpIfJSReceiver @c;CallRuntime %ThrowSymbolIteratorInvalid _ _;c> Star f;InvokeIntrinsic %CreateAsyncFromSyncIterator f _;b> Star it;GetNamedProperty it 'next _;Star n",
];
/// Principio y final de `yield*`. Las formas de reanudar se numeran desde el `return`, que en la 15 dejó de ser la 1.
const DELEGA: [(&str, &str); 2] = [
    ("LdaUndefined;Star i;LdaZero;Star m;l> Ldar m;SwitchOnSmiNoFeedback _ #2 #1;CallProperty1 n it i _", "GetNamedProperty _ 'value _;Star s;LdaSmi #1;TestReferenceEqual m;JumpIfFalse @z"),
    ("LdaUndefined;Star i;LdaZero;Star m;l> Ldar m;SwitchOnSmiNoFeedback _ #2 #2;CallProperty1 n it i _", "GetNamedProperty _ 'value _;Star s;LdaSmi #2;TestReferenceEqual m;JumpIfFalse @z"),
];
const LLAMA: &str = "CallProperty0 n it _;Star r;JumpIfJSReceiver @a;CallRuntime %ThrowIteratorResultNotAnObject r _;a> GetNamedProperty r 'done _;JumpIfToBooleanTrue @x";
const LLAMA_ASINC: &[&str] = &[
    "CallProperty0 n it _;Star v;Mov _ _;InvokeIntrinsic %Async* _ _;SuspendGenerator _ _ _ _;ResumeGenerator _ _ _;Star w;InvokeIntrinsic %GeneratorGetResumeMode _ _;Star m;LdaZero;TestReferenceEqual m;JumpIfTrue @k;Ldar w;ReThrow;k> Ldar w;Mov w r;JumpIfJSReceiver @a;CallRuntime %ThrowIteratorResultNotAnObject r _;a> GetNamedProperty r 'done _;JumpIfToBooleanTrue @x",
    "CallProperty0 n it _;Star v;Mov _ _;InvokeIntrinsic %Async* _ _;SuspendGenerator _ _ _ _;ResumeGenerator _ _ _;Star w;InvokeIntrinsic %GeneratorGetResumeMode _ _;Star m;LdaZero;TestReferenceEqual m;JumpIfTrue @k;Ldar w;ReThrow;k> Ldar w;Star r;JumpIfJSReceiver @a;CallRuntime %ThrowIteratorResultNotAnObject r _;a> GetNamedProperty r 'done _;JumpIfToBooleanTrue @x",
];
const CIERRA: &str = "Ldar d;JumpIfToBooleanTrue @e;Mov #-1 c;GetNamedProperty it 'return _;JumpIfUndefinedOrNull @e;Star f;CallProperty0 f it _;JumpIfJSReceiver @e;Star x;CallRuntime %ThrowIteratorResultNotAnObject x _;Jump @e;Star c;LdaZero;TestReferenceEqual _;JumpIfTrue @e;Ldar c;ReThrow;e> _";
const CIERRA_ASINC: &str = "Ldar d;JumpIfToBooleanTrue @e;Mov #-1 c;GetNamedProperty it 'return _;JumpIfUndefinedOrNull @e;Star f;CallProperty0 f it _;Star v;Mov _ _;InvokeIntrinsic %Async* _ _;SuspendGenerator _ _ _ _;ResumeGenerator _ _ _;Star w;InvokeIntrinsic %GeneratorGetResumeMode _ _;Star m;LdaZero;TestReferenceEqual m;JumpIfTrue @k;Ldar w;ReThrow;k> Ldar w;JumpIfJSReceiver @e;Star x;CallRuntime %ThrowIteratorResultNotAnObject x _;Jump @e;Star c;LdaZero;TestReferenceEqual _;JumpIfTrue @e;Ldar c;ReThrow;e> _";
const TABLA: &str = "Ldar o;TestTypeOf #0;Mov o t;JumpIfFalse @d;LdaSmi _;Star y;TestGreaterThanOrEqual t _;JumpIfFalse @d;LdaSmi _;Star y;TestLessThanOrEqual t _;JumpIfFalse @d;Ldar t;BitwiseOrSmi #0 _;Star y;TestEqualStrict t _;JumpIfFalse @d;Ldar y;SwitchOnSmiNoFeedback _ _ _;d> _";

impl B<'_> {
    fn pos(&self, k: usize) -> u32 { self.c.ins.get(k).map_or_else(|| self.c.ins.last().map_or(0, |i| i.fin), |i| i.pos) }

    fn casa(&self, k: usize, p: &'static str, e: Option<&Casado>) -> Option<Casado> { casa(self.ar, self.c, k, p, e) }

    /// Busca las secuencias conocidas. Si algo de un iterador no encaja, la función entera se baja literalmente.
    /// Apunta, con la traza, qué secuencia no encaja.
    fn pide<T>(&self, _k: usize, _n: u32, o: Option<T>) -> Option<T> {
        #[cfg(feature = "traza")]
        if o.is_none() { eprintln!("plantilla {_n} en {}", self.pos(_k)) }
        o
    }

    fn plantillas(&self) -> Option<FxHashMap<usize, Hallada>> {
        let ins = &self.c.ins;
        let mut r: FxHashMap<usize, Hallada> = FxHashMap::default();
        // Iteradores abiertos: registros del patrón, y si es asíncrono.
        let mut abiertos: Vec<(Casado, bool)> = vec![];
        let mut k = 0;
        let delega = DELEGA[(self.ar.m.t.valor("ResumeMode", "kReturn") == Some(2)) as usize];
        let par = |c: &Casado| c.copias.iter().map(|x| (x.1, x.2)).collect::<Vec<_>>();
        while k < ins.len() {
            let op = ins[k].op;
            let mut pon = |que: Plantilla, copias: Vec<(i32, i32)>, tras: Vec<(i32, i32)>, sigue: u32, hasta: usize| { r.insert(k, Hallada { que, copias, tras, sigue, hasta }); hasta };
            let asinc = op == "GetNamedProperty";
            if op == "GetIterator" || asinc && self.ar.m.raiz_de(self.con(ins[k].a[1])) == "async_iterator_symbol" {
                let a = self.pide(k, 1, (if asinc { ABRE_ASINC } else { ABRE }).iter().find_map(|p| self.casa(k, p, None)))?;
                // `yield*`: lo que sigue es siempre igual.
                if let Some(q) = self.casa(a.sigue, delega.0, Some(&a)) {
                    let j = self.pide(k, 2, (q.sigue..ins.len()).find(|j| ins[*j].op == "JumpLoop" && ins[*j].salto(&self.c.constantes) == Some(Ok(q.a("l")))))?;
                    let z = self.pide(k, 3, self.casa(j + 1, delega.1, Some(&q)))?;
                    let h = self.pide(k, 4, ins.iter().position(|i| i.pos == z.a("z")))?;
                    k = pon(Plantilla::Delega { o: a.r("o"), v: z.r("s") }, par(&a).into_iter().chain(par(&q)).collect(), par(&z), z.a("z"), h);
                    continue;
                }
                // `[...x]`.
                if !asinc && let Some(q) = self.casa(a.sigue, "l> CallProperty0 n it _;Star r;JumpIfJSReceiver @a2;CallRuntime %ThrowIteratorResultNotAnObject r _;a2> GetNamedProperty r 'done _;JumpIfToBooleanTrue @x;GetNamedProperty r 'value _;StaInArrayLiteral m i _;Ldar i;Inc _;Star i;JumpLoop @l _ _;x> _", Some(&a)) {
                    k = pon(Plantilla::Expande { o: a.r("o"), m: q.r("m"), i: q.r("i") }, par(&a).into_iter().chain(par(&q)).collect(), vec![], q.a("x"), q.sigue - 1);
                    continue;
                }
                let d = self.pide(k, 5, self.casa(a.sigue, "LdaFalse;Star d", Some(&a)))?;
                let mut e = d.clone();
                e.copias.clear();
                let h = d.sigue;
                let co = par(&a).into_iter().chain(par(&d)).collect();
                pon(Plantilla::Abre { o: a.r("o"), it: a.r("it"), n: a.r("n"), d: Some(d.r("d")), asinc }, co, vec![], self.pos(h), h);
                // De los que usan los mismos registros solo queda el último.
                abiertos.retain(|x| x.0.r("d") != e.r("d"));
                abiertos.push((e, asinc));
                k = h;
                continue;
            }
            if op == "Ldar" {
                if let Some(t) = self.casa(k, TABLA, None) {
                    let h = t.sigue - 1;
                    // El propio `switch` se baja después, con sus destinos.
                    k = pon(Plantilla::Tabla { x: t.r("o"), t: t.r("t") }, par(&t), vec![], t.a("d"), h);
                    continue;
                }
                if let Some((q, asinc)) = abiertos.iter().find(|x| x.0.r("d") == ins[k].a[0]).map(|x| (limpio(&x.0), x.1)) {
                    if let Some(z) = self.casa(k, if asinc { CIERRA_ASINC } else { CIERRA }, Some(&q)) {
                        // Cerrado, sus registros quedan para otra cosa.
                        abiertos.retain(|x| x.0.r("d") != q.r("d"));
                        k = pon(Plantilla::Cierra { it: q.r("it"), asinc }, par(&z), vec![], z.a("e"), z.sigue - 1);
                        continue;
                    }
                    if asinc { return self.pide(k, 99, None) }
                    let s = self.pide(k, 6, self.casa(k, "Ldar d;JumpIfToBooleanTrue @x;LdaTrue;Star d", Some(&q)))?;
                    let u = self.pide(k, 7, self.casa(s.sigue, LLAMA, Some(&s)))?;
                    let (antes, medio) = (par(&s), par(&u));
                    if let Some(z) = self.casa(u.sigue, "GetNamedProperty r 'value _;Star r;LdaFalse;Star d;Ldar r;Jump @m;x> LdaUndefined;m> _", Some(&u)) {
                        k = pon(Plantilla::Toma { it: q.r("it"), si: None, usa: true }, antes.into_iter().chain(medio).chain(par(&z)).collect(), vec![], z.a("m"), z.sigue - 1);
                        continue;
                    }
                    if let Some(z) = self.casa(u.sigue, "GetNamedProperty r 'value _;Star r;LdaFalse;Star d;Ldar r;JumpIfNotUndefined @m;x> _", Some(&u)) {
                        k = pon(Plantilla::Toma { it: q.r("it"), si: Some(z.a("m")), usa: true }, antes.into_iter().chain(medio).chain(par(&z)).collect(), vec![], z.a("x"), z.sigue - 1);
                        continue;
                    }
                    let z = self.pide(k, 8, self.casa(u.sigue, "LdaFalse;Star d;x> _", Some(&u)))?;
                    k = pon(Plantilla::Toma { it: q.r("it"), si: None, usa: false }, antes.into_iter().chain(medio).chain(par(&z)).collect(), vec![], z.a("x"), z.sigue - 1);
                    continue;
                }
            }
            if op == "CreateEmptyArrayLiteral" && let Some(z) = abiertos.iter().find_map(|x| {
                let q = limpio(&x.0);
                self.casa(k, "CreateEmptyArrayLiteral _;Star m;Ldar d;JumpIfToBooleanTrue @x;LdaZero;Star i;LdaTrue;Star d;l> CallProperty0 n it _;Star r;JumpIfJSReceiver @a;CallRuntime %ThrowIteratorResultNotAnObject r _;a> GetNamedProperty r 'done _;JumpIfToBooleanTrue @x;GetNamedProperty r 'value _;StaInArrayLiteral m i _;Ldar i;Inc _;Star i;JumpLoop @l _ _;x> _", Some(&q))
            }) {
                k = pon(Plantilla::Resto { it: z.r("it"), m: z.r("m") }, par(&z), vec![], z.a("x"), z.sigue - 1);
                continue;
            }
            if op == "LdaTrue" && let Some(i1) = ins.get(k + 1) && i1.op == "Star" && let Some((q, asinc)) = abiertos.iter().find(|x| x.0.r("d") == i1.a[0]).map(|x| (limpio(&x.0), x.1)) {
                let s = self.pide(k, 9, self.casa(k, "LdaTrue;Star d", Some(&q)))?;
                let u = self.pide(k, 10, if asinc { LLAMA_ASINC.iter().find_map(|p| self.casa(s.sigue, p, Some(&s))) } else { self.casa(s.sigue, LLAMA, Some(&s)) })?;
                let z = self.pide(k, 11, self.casa(u.sigue, "GetNamedProperty r 'value _;Star v2;LdaFalse;Star d", Some(&u)))?;
                k = pon(Plantilla::Paso { it: q.r("it"), v: Some(z.r("v2")), sale: u.a("x"), asinc }, par(&s).into_iter().chain(par(&u)).collect(), par(&z), self.pos(z.sigue), z.sigue);
                continue;
            }
            k += 1;
        }
        Some(r)
    }

    fn con(&self, i: i32) -> Val { self.c.constantes.get(i as usize).copied().unwrap_or(Val::Nada) }

    fn cadena(&self, i: i32) -> Result<Ex, String> { self.constante(self.con(i)) }

    fn constante(&self, v: Val) -> Result<Ex, String> {
        let m = &self.ar.m;
        if let Some(n) = Memoria::smi(v) { return Ok(Ex::num(n as f64)) }
        if let Val::Raiz(_) = v {
            let n = m.raiz_de(v);
            match n {
                "undefined_value" => return Ok(Ex::Indef), "null_value" => return Ok(Ex::Nulo), "true_value" => return Ok(Ex::Bool(true)), "false_value" => return Ok(Ex::Bool(false)),
                "the_hole_value" | "tdz_hole_value" => return Ok(Ex::Vacio), "nan_value" => return Ok(Ex::num(f64::NAN)), "minus_zero_value" => return Ok(Ex::num(-0.0)), "infinity_value" => return Ok(Ex::num(f64::INFINITY)), "minus_infinity_value" => return Ok(Ex::num(f64::NEG_INFINITY)),
                "class_fields_symbol" => return Ok(CAMPOS),
                _ => {}
            }
            if n.ends_with("_symbol") {
                return match m.cadena(v).map(|s| String::from_utf16_lossy(&s)) { Some(s) if s.starts_with("Symbol.") => Ok(Ex::Global(cad("Symbol")).prop(Ex::Str(cad(&s[7..])))), _ => Err(format!("símbolo interno {n}")) };
            }
        }
        if let Some(s) = m.cadena(v) { return Ok(Ex::Str(s)) }
        if let Val::Obj(o) = v {
            match m.clase(v) {
                "heap_number" => if let Some(n) = m.numero(o, m.t.w, 8) { return Ok(Ex::num(f64::from_bits(n))) },
                "bigint" => return entero_grande(m, o),
                _ => {}
            }
        }
        Err(match v { Val::Lectura(p, d) => format!("constante del montón de solo lectura ({p}:{d:#x}) que la tabla de esta compilación de V8 no conoce"), Val::Obj(_) => format!("constante de tipo «{}»", m.clase(v)), Val::Raiz(_) => format!("constante interna {}", m.raiz_de(v)), _ => "constante inexistente".into() })
    }

    fn mensaje(&self, n: &str, arg: Option<Ex>) -> Ex {
        let t = self.ar.m.t.mensajes.iter().find(|x| x.0 == n).map_or("", |x| x.1);
        texto(t, arg)
    }

    fn casilla(&self, a: Ambito, s: u32) -> Ex {
        let Some(n) = self.nom.nombre(a, s) else { return Ex::Casilla(a, s) };
        match n.as_str() {
            "this" => Ex::Este,
            "new.target" | ".new.target" => Ex::NewTarget,
            ".this_function" => Ex::Interna("%fn_fuera"),
            ".home_object" | ".static_home_object" => Ex::Interna("%casa"),
            ".generator_object" => Ex::Interna("%gen"),
            "arguments" if self.nom.info(a).is_some_and(|i| i.tipo == "FUNCTION_SCOPE") => Ex::Args,
            _ => Ex::Casilla(a, s),
        }
    }

    /// Escritura en una casilla. `None` si solo prepara algo que la sintaxis ya hace.
    fn escribe(&self, a: Ambito, s: u32, v: Ex, previa: Option<&Instr>, vacia: bool) -> Result<Option<Ex>, String> {
        let n = self.nom.nombre(a, s);
        match n.as_deref() {
            Some("this" | "new.target" | ".new.target" | ".this_function" | ".home_object" | ".static_home_object" | ".generator_object" | ".brand") => return Ok(None),
            Some("arguments") if self.nom.info(a).is_some_and(|i| i.tipo == "FUNCTION_SCOPE") => return if previa.is_some_and(|i| i.op.ends_with("Arguments") || i.op == "Star") { Ok(None) } else { Err("cambia el valor de `arguments`".into()) },
            // El nombre de una clase dentro de ella.
            Some(n) if self.nom.de_clase(a) && !n.starts_with(['#', '.']) => return Ok(None),
            Some(n) if n.starts_with('#') && vacia => return Ok(None),
            Some(n) if n.starts_with(".class-field") && vacia => return Ok(None),
            _ => {}
        }
        if let Ambito::Local(l) = a && self.alias.contains_key(&(l, s)) && previa.is_some_and(|i| i.op == "Ldar" && i.a[0] > 2) && self.alias[&(l, s)] == (previa.map_or(0, |i| i.a[0]) - 3) as u32 { return Ok(None) }
        if self.nom.propio(a, s).is_some() { return if previa.is_some_and(|i| i.op == "Ldar" && i.a[0] == -2) { Ok(None) } else { Err("cambia el nombre propio de la función".into()) } }
        Ok(Some(Ex::Asigna(Ex::Casilla(a, s).b(), v.b())))
    }

    fn nuevo_ambito(&mut self, padre: Ambito, v: Val, ops: &mut Vec<Op>) -> Result<Ambito, String> {
        let i = ambito(&self.ar.m, v)?;
        let n = self.ambitos.len() as u32;
        self.ambitos.push(Ex::Entorno(padre));
        self.nom.locales.push(Rc::new(i));
        ops.push(Op::Ambito(n, Ex::Entorno(padre)));
        Ok(Ambito::Local(n))
    }

    fn arriba(&self, a: Ambito, k: i32) -> Result<Ambito, String> { subir(&self.ambitos, a, k as u32).ok_or_else(|| "ámbito de cierres inexistente".into()) }

    fn func(&self, v: Val, ctx: Ambito) -> Result<Ex, String> {
        if let Val::Obj(o) = v && let Some(f) = self.ar.de.get(&o) { return Ok(Ex::Func(*f, Ex::Entorno(ctx).b())) }
        Err("cierre de algo que no es una función".into())
    }

    /// Claves y valores de la plantilla de un objeto literal.
    fn literal(&self, v: Val, ctx: Ambito) -> Result<(Vec<(Ex, Ex)>, u32), String> {
        let m = &self.ar.m;
        if m.raiz_de(v).starts_with("empty_object_boiler") { return Ok((vec![], 0)) }
        let Val::Obj(o) = v else { return Err("objeto literal sin plantilla".into()) };
        let (fl, e) = if m.t.version[0] < 12 {
            let mut e = m.matriz(v).ok_or("plantilla de objeto dañada")?;
            if e.is_empty() { return Err("plantilla de objeto vacía".into()) }
            let fl = Memoria::smi(e.remove(0)).ok_or("plantilla de objeto sin opciones")?;
            // Si sobra uno es el tamaño del almacén.
            if e.len() % 2 == 1 { e.pop(); }
            (fl, e)
        } else {
            let n = m.largo(o).ok_or("plantilla de objeto dañada")?;
            if n > m.palabras(o) { return Err("plantilla de objeto dañada".into()) }
            // La longitud cuenta elementos sueltos, no parejas.
            (Memoria::smi(m.pal(o, 3)).ok_or("plantilla de objeto dañada")?, (0..n / 2 * 2).map(|i| m.pal(o, 4 + i)).collect())
        };
        let mut r = vec![];
        for c in e.chunks_exact(2) { r.push((self.constante(c[0])?, self.valor(c[1], ctx, 0)?)) }
        Ok((r, fl as u32))
    }

    fn valor(&self, v: Val, ctx: Ambito, prof: u32) -> Result<Ex, String> {
        let m = &self.ar.m;
        if prof > 200 { return Err("literal demasiado anidado".into()) }
        // Hueco que el código rellena después.
        if m.raiz_de(v) == "uninitialized_value" { return Ok(Ex::Nulo) }
        match m.clase(v) {
            "shared_function_info" => self.func(v, ctx),
            "object_boilerplate_description" => self.objeto(v, ctx, false),
            "array_boilerplate_description" => self.matriz(v, ctx, prof),
            _ => self.constante(v),
        }
    }

    fn objeto(&self, v: Val, ctx: Ambito, sin_padre: bool) -> Result<Ex, String> {
        let (e, fl) = self.literal(v, ctx)?;
        let mut r: Vec<Miembro> = e.into_iter().map(|(k, v)| Miembro::Valor(k, v)).collect();
        if sin_padre || fl & 16 != 0 { r.insert(0, Miembro::Valor(Ex::Interna("__proto__"), Ex::Nulo)) }
        Ok(Ex::Objeto(r))
    }

    fn matriz(&self, v: Val, ctx: Ambito, prof: u32) -> Result<Ex, String> {
        let m = &self.ar.m;
        let Val::Obj(o) = v else { return Ok(Ex::Matriz(vec![])) };
        let e = m.pal(o, 2);
        if m.clase(e) == "fixed_double_array" {
            let Val::Obj(d) = e else { return Err("matriz dañada".into()) };
            let n = m.largo(d).ok_or("matriz dañada")?;
            if n > m.palabras(d) { return Err("matriz dañada".into()) }
            return Ok(Ex::Matriz((0..n).map(|i| m.numero(d, 2 * m.t.w + i * 8, 8).map(|x| if x == 0xfff7_ffff_fff7_ffff { Ex::Vacio } else { Ex::num(f64::from_bits(x)) }).ok_or("matriz dañada")).collect::<Result<_, _>>()?));
        }
        Ok(Ex::Matriz(m.matriz(e).ok_or("matriz literal dañada")?.into_iter().map(|x| self.valor(x, ctx, prof + 1)).collect::<Result<_, _>>()?))
    }
}

fn limpio(c: &Casado) -> Casado { c.solo(&["it", "n", "d"]) }

fn texto(t: &str, arg: Option<Ex>) -> Ex {
    match (t.split_once('%'), arg) {
        (Some((a, b)), Some(Ex::Str(s))) => Ex::Str(cad(&format!("{a}{}{b}", String::from_utf16_lossy(&s)))),
        (Some((a, b)), Some(x)) => Ex::Plantilla(vec![cad(a), cad(b)], vec![x]),
        _ => Ex::Str(cad(t)),
    }
}

fn entero_grande(m: &Memoria, o: u32) -> Result<Ex, String> {
    let b = m.numero(o, m.t.w, 4).ok_or("entero grande dañado")? as u32;
    let n = m.t.bits("BigInt", "length", b) as usize;
    if n > m.palabras(o) { return Err("entero grande dañado".into()) }
    // De dígitos de 64 bits a decimal.
    let mut d: Vec<u32> = vec![];
    for i in 0..n { let x = m.numero(o, 2 * m.t.w + i * 8, 8).ok_or("entero grande dañado")?; d.extend([x as u32, (x >> 32) as u32]) }
    if d.len() > 20_000 { return Err("entero grande desmedido".into()) }
    let mut s: Vec<String> = vec![];
    while d.last() == Some(&0) { d.pop(); }
    while !d.is_empty() {
        let mut r = 0u64;
        for x in d.iter_mut().rev() { let v = r << 32 | *x as u64; *x = (v / 1_000_000_000) as u32; r = v % 1_000_000_000 }
        while d.last() == Some(&0) { d.pop(); }
        s.push(if d.is_empty() { r.to_string() } else { format!("{r:09}") });
    }
    if s.is_empty() { s.push("0".into()) }
    if b & 1 == 1 { s.push("-".into()) }
    s.reverse();
    Ok(Ex::BigInt(Arc::from(s.concat())))
}

/// Ámbitos de fuera de la función, del más cercano al más lejano.
pub fn padres(ar: &Archivo, f: &Funcion) -> Vec<Rc<Info>> {
    let mut r: Vec<Rc<Info>> = vec![];
    let mut v = f.ambito.as_ref().and_then(|a| a.fuera);
    while let Some(x) = v && r.len() < 4096 {
        let Ok(i) = ambito(&ar.m, x) else { break };
        v = i.fuera;
        r.push(Rc::new(i));
    }
    r
}

pub fn bajar(ar: &Archivo, f: &Funcion, c: &Codigo, principal: bool, abrevia: bool) -> Result<Option<Bajada>, String> {
    let b = B { ar, f, c, ambitos: vec![], nom: Nombres { locales: vec![], padres: padres(ar, f) }, alias: FxHashMap::default(), reanuda: FxHashMap::default() };
    let hechas = if abrevia { match b.plantillas() { Some(h) => h, None => return Ok(None) } } else { FxHashMap::default() };
    b.bloques(principal, hechas).map(Some)
}

impl B<'_> {
    fn bloques(mut self, principal: bool, hechas: FxHashMap<usize, Hallada>) -> Result<Bajada, String> {
        let c = self.c;
        let ins = &c.ins;
        let pos: Vec<u32> = ins.iter().map(|i| i.pos).collect();
        let fin = ins.last().map_or(0, |i| i.fin);
        let valida = |p: u32| pos.binary_search(&p).map(|_| p).map_err(|_| format!("salto a {p}, fuera de las instrucciones"));
        let mut ini = vec![0u32];
        for (k, i) in ins.iter().enumerate() {
            if let Some(d) = i.salto(&c.constantes) { ini.push(valida(d?)?); ini.push(i.fin) }
            if i.op == "SwitchOnSmiNoFeedback" { for (_, d) in i.casos(&c.constantes)? { ini.push(valida(d)?) } ini.push(i.fin) }
            if matches!(i.op, "Return" | "Throw" | "ReThrow" | "SuspendGenerator" | "Abort") { ini.push(i.fin) }
            if let Some(h) = hechas.get(&k) { ini.push(valida(h.sigue)?); ini.push(i.pos); if let Some(p) = ins.get(h.hasta) { ini.push(p.pos) } }
        }
        let mut man = vec![];
        for &(a, b, h, r) in &c.manejadores {
            let h = valida(h)?;
            let borde = |p: u32| match pos.binary_search(&p) { Ok(_) => p, Err(k) => pos.get(k).copied().unwrap_or(fin) };
            let (a, b) = (borde(a), borde(b));
            ini.extend([a, b, h]);
            if a < b { man.push((a, b, h, r)) }
        }
        // Lo que envuelve el cuerpo de una función asíncrona o generadora lo hace la propia sintaxis.
        if self.f.clase.contains("Async") || self.f.clase.contains("Generator") {
            man.retain(|m| {
                let mut k = pos.binary_search(&m.2).unwrap_or(0);
                for _ in 0..24 {
                    let Some(i) = ins.get(k) else { return true };
                    if i.op == "InvokeIntrinsic" { return !matches!(ar_intr(self.ar, i), "AsyncFunctionReject" | "AsyncGeneratorReject" | "GeneratorClose") }
                    if i.op == "Jump" { k = match i.salto(&c.constantes) { Some(Ok(d)) => pos.binary_search(&d).unwrap_or(ins.len()), _ => return true }; continue }
                    if i.op.starts_with("Jump") || i.op.starts_with("Call") || matches!(i.op, "Return" | "Throw" | "ReThrow") { return true }
                    k += 1;
                }
                true
            });
        }
        // V8 las guarda de fuera a dentro; aquí manda la interior.
        man.sort_by_key(|m| (m.1 - m.0, std::cmp::Reverse(m.0)));
        ini.retain(|p| *p < fin);
        ini.sort_unstable();
        ini.dedup();
        if ini.is_empty() || ins.is_empty() { return Err("función sin código".into()) }
        if man.len().saturating_mul(ini.len()) > 50_000_000 { return Err("demasiados manejadores de excepciones".into()) }
        let b_de = |p: u32| ini.binary_search(&p).map(|x| x as u32).map_err(|_| "salto fuera de los bloques".to_string());
        self.suspensiones();
        let mut bloques: Vec<Bloque> = ini.iter().map(|p| Bloque { ops: vec![], fin: Fin::Nada, man: vec![], pos: *p }).collect();
        for x in &mut bloques { for m in &man { if m.0 <= x.pos && x.pos < m.1 { let h = b_de(m.2)?; if !x.man.contains(&h) { x.man.push(h) } } } }
        // Entrada: parámetros, `new.target` y, en el programa, las variables léxicas.
        let mut e = Estado { ctx: Ambito::Padre(0), regs: FxHashMap::default(), acc: None };
        let mut ent: Vec<Op> = vec![];
        if principal {
            e.ctx = Ambito::Ninguno;
            if let Some(a) = &self.f.ambito {
                let n = self.ambitos.len() as u32;
                self.ambitos.push(Ex::Entorno(Ambito::Ninguno));
                let a = Rc::new(a.clone());
                self.nom.locales.push(a.clone());
                e.ctx = Ambito::Local(n);
                ent.push(Op::Ambito(n, Ex::Entorno(Ambito::Ninguno)));
                for (s, n) in &a.nombres { if !matches!(n.first(), Some(0x2e | 0x23)) && **n != *cad("this") { ent.push(Op::Haz(Ex::Asigna(Ex::Casilla(e.ctx, *s).b(), Ex::Vacio.b()))) } }
            }
        }
        for i in 0..self.f.formales.min(65_535) { ent.push(Op::Pon(PARAM + i, Ex::Param(i))) }
        if let Some(r) = c.nt && !generadora(self.f.clase) && !self.f.clase.contains("Async") { ent.push(Op::Pon(self.reg(r)?, Ex::NewTarget)) }
        self.mapeados();
        let mut visto: Vec<Option<Estado>> = vec![None; ini.len()];
        visto[0] = Some(e);
        let mut pila = vec![0u32];
        while let Some(x) = pila.pop() {
            let Some(mut e) = visto[x as usize].clone() else { continue };
            // El contexto de un manejador es el que había al entrar en su zona.
            for h in bloques[x as usize].man.clone() {
                if visto[h as usize].is_some() { continue }
                let Some(m) = man.iter().find(|m| b_de(m.2) == Ok(h) && m.0 <= ini[x as usize] && ini[x as usize] < m.1) else { continue };
                let ctx = if m.3 == -1 { e.ctx } else { e.regs.get(&m.3).copied().ok_or("zona protegida sin contexto")? };
                visto[h as usize] = Some(Estado { ctx, regs: e.regs.clone(), acc: None });
                pila.push(h);
            }
            let hasta = ini.get(x as usize + 1).copied().unwrap_or(fin);
            let (mut ops, f) = self.bloque(ini[x as usize], hasta, fin, &mut e, &hechas, &b_de)?;
            if man.iter().any(|m| m.2 == ini[x as usize]) { ops.insert(0, Op::Pon(ACC, Ex::Capturada)) }
            f.sig(&mut |s| if visto[s as usize].is_none() { visto[s as usize] = Some(e.clone()); pila.push(s) });
            bloques[x as usize].ops = ops;
            bloques[x as usize].fin = f;
        }
        // Nada salta a la entrada: así se le puede anteponer lo que haga falta.
        let n = bloques.len() as u32;
        let primero = std::mem::replace(&mut bloques[0], Bloque { ops: ent, fin: Fin::Salta(n), man: vec![], pos: 0 });
        bloques.push(primero);
        for x in &mut bloques[1..] { x.fin.sig_mut(&mut |s| if *s == 0 { *s = n }); x.man.iter_mut().for_each(|s| if *s == 0 { *s = n }) }
        self.sueltas(&mut bloques);
        Ok(Bajada { cuerpo: Cuerpo { bloques, ambitos: self.ambitos, nvars: 0 }, nombres: self.nom, alias: self.alias })
    }

    /// Con `arguments` ligado a los parámetros, la casilla de cada uno es el propio parámetro.
    fn mapeados(&mut self) {
        let ins = &self.c.ins;
        let Some(k) = ins.iter().position(|i| i.op == "CreateMappedArguments") else { return };
        for w in ins[..k].windows(2) { if w[0].op == "Ldar" && w[0].a[0] > 2 && w[1].op.starts_with("StaCurrentContextSlot") { self.alias.insert((0, w[1].a[0] as u32), (w[0].a[0] - 3) as u32); } }
    }

    fn suspensiones(&mut self) {
        let ins = &self.c.ins;
        let gen_ = generadora(self.f.clase);
        for (k, i) in ins.iter().enumerate() {
            if i.op != "SuspendGenerator" { continue }
            let q = if gen_ && i.a[3] == 0 { None } else {
                match ins[..k].iter().rev().find(|i| i.op != "Mov") { Some(p) if p.op == "InvokeIntrinsic" => Some(ar_intr(self.ar, p).contains("Await") && !ar_intr(self.ar, p).contains("Yield")), _ => Some(false) }
            };
            self.reanuda.insert(i.fin, q);
        }
    }

    /// Las casillas de un ámbito que ningún cierre ve son variables corrientes.
    fn sueltas(&self, b: &mut [Bloque]) {
        let mut vistos = vec![false; self.ambitos.len()];
        for x in b.iter() { x.cada(&mut |e| if let Ex::Func(_, a) = e && let Ex::Entorno(mut a) = **a {
            while let Ambito::Local(n) = a { if std::mem::replace(&mut vistos[n as usize], true) { break } a = match self.ambitos[n as usize] { Ex::Entorno(a) => a, _ => break } }
        }) }
        let mut ids: FxHashMap<(u32, u32), Var> = FxHashMap::default();
        let mut var = |a: u32, s: u32| -> Option<Var> {
            if vistos[a as usize] || self.alias.contains_key(&(a, s)) || self.nom.nombre(Ambito::Local(a), s).is_some_and(|n| n.starts_with(['#', '.'])) || self.nom.propio(Ambito::Local(a), s).is_some() || self.nom.de_clase(Ambito::Local(a)) { return None }
            let n = ids.len() as u32;
            Some(SUELTA + *ids.entry((a, s)).or_insert(n))
        };
        for x in b.iter_mut() {
            for o in &mut x.ops { if let Op::Haz(Ex::Asigna(d, e)) = o && let Ex::Casilla(Ambito::Local(a), s) = **d && let Some(v) = var(a, s) { *o = Op::Pon(v, e.toma()) } }
            x.cambia(&mut |e| if let Ex::Casilla(Ambito::Local(a), s) = e && let Some(v) = var(*a, *s) { *e = Ex::Var(v) });
        }
    }

    fn reg(&self, r: i32) -> Result<Var, String> {
        let n = self.ar.m.t.registro0.wrapping_sub(r);
        if r > 2 { return if r - 3 < 65_536 { Ok(PARAM + (r - 3) as u32) } else { Err("parámetro inexistente".into()) } }
        if r == 2 { return Ok(ESTE) }
        if n < 0 || n as u32 >= PARAM { return Err("registro fuera del marco".into()) }
        Ok(n as u32)
    }

    fn lee(&self, r: i32, e: &Estado) -> Result<Ex, String> {
        Ok(match r { 2 => Ex::Este, -1 => Ex::Entorno(e.ctx), -2 => FN, r => match e.regs.get(&r) { Some(a) => Ex::Entorno(*a), None => Ex::Var(self.reg(r)?) } })
    }

    fn copia(&self, de: i32, a: i32, e: &mut Estado, ops: &mut Vec<Op>) -> Result<(), String> {
        let amb = if de == -1 { Some(e.ctx) } else { e.regs.get(&de).copied() };
        if a == -1 { e.ctx = amb.ok_or("contexto desconocido")?; return Ok(()) }
        match amb { Some(x) => { e.regs.insert(a, x); } None => { let v = self.lee(de, e)?; e.regs.remove(&a); ops.push(Op::Pon(self.reg(a)?, v)) } }
        Ok(())
    }

    fn halla(&self, h: &Hallada, e: &mut Estado, ops: &mut Vec<Op>, b_de: &dyn Fn(u32) -> Result<u32, String>) -> Result<Fin, String> {
        for &(a, b) in &h.copias { self.copia(a, b, e, ops)? }
        let ay = |k: Ay, v: Vec<Ex>| Ex::Ayuda(k, v);
        let mut fin = Fin::Salta(b_de(h.sigue)?);
        e.acc = None;
        match h.que {
            Plantilla::Abre { o, it, n, d, asinc } => {
                let v = self.lee(o, e)?;
                e.regs.remove(&it); e.regs.remove(&n);
                ops.push(Op::Pon(self.reg(it)?, ay(if asinc { Ay::IteradorA } else { Ay::Iterador }, vec![v])));
                ops.push(Op::Pon(self.reg(n)?, Ex::Interna("%siguiente")));
                if let Some(d) = d { ops.push(Op::Pon(self.reg(d)?, Ex::Interna("%hecho"))) }
            }
            Plantilla::Paso { it, v, sale, asinc } => {
                let t = self.lee(it, e)?;
                let s = ay(if asinc { Ay::SiguienteA } else { Ay::Siguiente }, vec![t.clone()]);
                match v { Some(v) => { e.regs.remove(&v); ops.push(Op::Pon(self.reg(v)?, s)) } None => ops.push(Op::Haz(s)) }
                fin = Fin::Si(Ex::Bin(Bin::IgE, ay(Ay::Vivo, vec![t]).b(), Ex::Indef.b()), b_de(sale)?, b_de(h.sigue)?);
            }
            Plantilla::Toma { it, si, usa } => {
                let s = ay(Ay::Siguiente, vec![self.lee(it, e)?]);
                ops.push(if usa { Op::Pon(ACC, s) } else { Op::Haz(s) });
                if let Some(m) = si { fin = Fin::Si(Ex::Bin(Bin::IgE, Ex::Var(ACC).b(), Ex::Indef.b()), b_de(h.sigue)?, b_de(m)?) }
            }
            Plantilla::Cierra { it, asinc } => ops.push(Op::Haz(ay(if asinc { Ay::CierraA } else { Ay::Cierra }, vec![self.lee(it, e)?]))),
            Plantilla::Expande { o, m, i } => { let v = ay(Ay::ExpandeEn, vec![self.lee(m, e)?, self.lee(o, e)?, self.lee(i, e)?]); ops.push(Op::Pon(self.reg(i)?, v)) }
            Plantilla::Resto { it, m } => { let v = ay(Ay::RestoIter, vec![self.lee(it, e)?]); e.regs.remove(&m); ops.push(Op::Pon(self.reg(m)?, v)) }
            Plantilla::Delega { o, v } => { let x = Ex::YieldDe(self.lee(o, e)?.b()); e.regs.remove(&v); ops.push(Op::Pon(self.reg(v)?, x)) }
            Plantilla::Tabla { x, t } => {
                self.copia(x, t, e, ops)?;
                let i = self.c.ins.get(h.hasta.wrapping_sub(1)).ok_or("tabla de saltos perdida")?;
                let c = i.casos(&self.c.constantes)?.into_iter().map(|(v, p)| Ok((Ex::num(v as f64), b_de(p)?))).collect::<Result<Vec<_>, String>>()?;
                fin = Fin::Elige(self.lee(t, e)?, c, b_de(h.sigue)?);
            }
        }
        for &(a, b) in &h.tras { self.copia(a, b, e, ops)? }
        Ok(fin)
    }

    fn bloque(&mut self, desde: u32, hasta: u32, fin_: u32, e: &mut Estado, hechas: &FxHashMap<usize, Hallada>, b_de: &dyn Fn(u32) -> Result<u32, String>) -> Result<(Vec<Op>, Fin), String> {
        let c = self.c;
        let ar = self.ar;
        let t = ar.m.t;
        let mut ops: Vec<Op> = vec![];
        let mut k = c.ins.partition_point(|i| i.pos < desde);
        let sigue = if hasta < fin_ { Fin::Salta(b_de(hasta)?) } else { Fin::Nada };
        while let Some(i) = c.ins.get(k) && i.pos < hasta {
            if let Some(h) = hechas.get(&k) { let f = self.halla(h, e, &mut ops, b_de)?; return Ok((ops, f)) }
            k += 1;
            let acc = match e.acc { Some(a) => Ex::Entorno(a), None => Ex::Var(ACC) };
            let previa = k.checked_sub(2).and_then(|p| c.ins.get(p));
            let r = |n: usize, s: &Self| s.lee(i.a[n], e);
            let ay = |k: Ay, v: Vec<Ex>| Ex::Ayuda(k, v);
            let mut pon: Option<Ex> = None;
            let binario = |o: Bin, s: &Self| -> Result<Option<Ex>, String> { Ok(Some(Ex::Bin(o, s.lee(i.a[0], e)?.b(), Ex::Var(ACC).b()))) };
            let corto = |o: Bin| Some(Ex::Bin(o, Ex::Var(ACC).b(), Ex::num(i.a[0] as f64).b()));
            let mut op = i.op;
            // Las variantes de casilla solo dicen al motor cómo guardarla.
            for (a, b) in [("ImmutableC", "C"), ("ScriptC", "C"), ("NoCell", "")] { if (op.starts_with("Lda") || op.starts_with("Sta")) && op.contains("ContextSlot") && !op.contains("Lookup") && op.contains(a) {
                op = match op.replace(a, b).as_str() { "LdaCurrentContextSlot" | "LdaCurrentContextSlotNoCell" => "LdaCurrentContextSlot", "LdaContextSlot" | "LdaContextSlotNoCell" => "LdaContextSlot", "StaCurrentContextSlot" => "StaCurrentContextSlot", "StaContextSlot" => "StaContextSlot", _ => op };
            } }
            match op {
                "LdaZero" => pon = Some(Ex::num(0.0)), "LdaSmi" => pon = Some(Ex::num(i.a[0] as f64)),
                "LdaUndefined" => pon = Some(Ex::Indef), "LdaNull" => pon = Some(Ex::Nulo), "LdaTheHole" => pon = Some(Ex::Vacio), "LdaTrue" => pon = Some(Ex::Bool(true)), "LdaFalse" => pon = Some(Ex::Bool(false)),
                "LdaConstant" => {
                    // Listas y descripciones para el motor: solo las leen las funciones internas.
                    let v = self.con(i.a[0]);
                    pon = Some(if matches!(ar.m.clase(v), "fixed_array" | "class_boilerplate" | "scope_info" | "shared_function_info") || ar.m.raiz_de(v) == "empty_fixed_array" { Ex::Interna("%datos") } else { self.constante(v)? });
                }
                "Ldar" => { e.acc = if i.a[0] == -1 { Some(e.ctx) } else { e.regs.get(&i.a[0]).copied() }; if e.acc.is_none() { ops.push(Op::Pon(ACC, self.lee(i.a[0], e)?)) } }
                "Star" => match e.acc { Some(a) => { e.regs.insert(i.a[0], a); } None => { e.regs.remove(&i.a[0]); ops.push(Op::Pon(self.reg(i.a[0])?, Ex::Var(ACC))) } },
                "Mov" => self.copia(i.a[0], i.a[1], e, &mut ops)?,
                "PushContext" => { e.regs.insert(i.a[0], e.ctx); e.ctx = e.acc.ok_or("contexto desconocido")? }
                "PopContext" => e.ctx = e.regs.get(&i.a[0]).copied().ok_or("contexto desconocido")?,
                "CreateFunctionContext" | "CreateFunctionContextWithCells" | "CreateBlockContext" => { let a = self.nuevo_ambito(e.ctx, self.con(i.a[0]), &mut ops)?; e.acc = Some(a) }
                "CreateCatchContext" => {
                    let v = r(0, self)?;
                    let a = self.nuevo_ambito(e.ctx, self.con(i.a[1]), &mut ops)?;
                    let s = self.nom.info(a).and_then(|i| i.nombres.first()).map_or(2, |x| x.0);
                    ops.push(Op::Haz(Ex::Asigna(Ex::Casilla(a, s).b(), v.b())));
                    e.acc = Some(a);
                }
                "CreateEvalContext" | "CreateWithContext" => return Err("usa `eval` o `with`: sus nombres no se pueden resolver sin ejecutar".into()),
                _ if op.contains("Lookup") => return Err("usa `eval` o `with`: sus nombres no se pueden resolver sin ejecutar".into()),
                "LdaContextSlot" | "LdaCurrentContextSlot" => {
                    let (a, s) = if op == "LdaContextSlot" { let a = match i.a[0] { -1 => e.ctx, r => e.regs.get(&r).copied().ok_or("contexto desconocido")? }; (self.arriba(a, i.a[2])?, i.a[1]) } else { (e.ctx, i.a[0]) };
                    pon = Some(self.casilla(a, s as u32));
                }
                "StaContextSlot" | "StaCurrentContextSlot" => {
                    let (a, s) = if op == "StaContextSlot" { let a = match i.a[0] { -1 => e.ctx, r => e.regs.get(&r).copied().ok_or("contexto desconocido")? }; (self.arriba(a, i.a[2])?, i.a[1]) } else { (e.ctx, i.a[0]) };
                    if let Some(x) = self.escribe(a, s as u32, acc, previa, previa.is_some_and(|p| p.op == "LdaTheHole"))? { ops.push(Op::Haz(x)) }
                }
                "LdaGlobal" | "LdaGlobalInsideTypeof" => { let Ex::Str(n) = self.cadena(i.a[0])? else { return Err("global sin nombre".into()) }; pon = Some(if op == "LdaGlobal" && *n == *cad("undefined") { Ex::Indef } else if op == "LdaGlobal" { Ex::Global(n) } else {
                    // `typeof x` no falla si `x` no existe: va siempre pegado a lo que lo usa.
                    let sig = c.ins.get(k).ok_or("`typeof` sin terminar")?;
                    k += 1;
                    let x = Ex::Un(Uni::Typeof, Ex::Global(n).b());
                    match sig.op { "TypeOf" => x, "TestTypeOf" => self.tipo(x, sig.a[0])?, _ => return Err("`typeof` de una global en una forma desconocida".into()) }
                }) }
                "StaGlobal" => { let Ex::Str(n) = self.cadena(i.a[0])? else { return Err("global sin nombre".into()) }; ops.push(Op::Haz(Ex::Asigna(Ex::Global(n).b(), acc.b()))) }
                "LdaModuleVariable" | "StaModuleVariable" => return Err("variables de un módulo ES, sin traducir".into()),
                "GetNamedProperty" => { let p = self.cadena(i.a[1])?; pon = Some(if p == CAMPOS { Ex::Indef } else { r(0, self)?.prop(p) }) }
                "GetNamedPropertyFromSuper" => pon = Some(Ex::SuperProp(self.cadena(i.a[1])?.b())),
                "GetKeyedProperty" | "GetEnumeratedKeyedProperty" => pon = Some(r(0, self)?.prop(acc)),
                "SetNamedProperty" => { let p = self.cadena(i.a[1])?; ops.push(Op::Haz(Ex::Asigna(r(0, self)?.prop(p).b(), acc.b()))) }
                "DefineNamedOwnProperty" => ops.push(Op::Haz(ay(Ay::Define, vec![r(0, self)?, self.cadena(i.a[1])?, acc]))),
                "SetKeyedProperty" => ops.push(Op::Haz(Ex::Asigna(r(0, self)?.prop(r(1, self)?).b(), acc.b()))),
                "DefineKeyedOwnProperty" | "DefineKeyedOwnPropertyInLiteral" => {
                    // La marca de los métodos privados: la pone `class`.
                    if e.acc.is_none() { ops.push(Op::Haz(ay(Ay::Define, vec![r(0, self)?, r(1, self)?, acc]))) }
                }
                "StaInArrayLiteral" => ops.push(Op::Haz(ay(Ay::Define, vec![r(0, self)?, r(1, self)?, acc]))),
                "SetPrototypeProperties" => {
                    let (l, _) = self.literal(self.con(i.a[0]), e.ctx)?;
                    for (p, v) in l { ops.push(Op::Haz(Ex::Asigna(Ex::Var(ACC).prop(Ex::Str(cad("prototype"))).prop(p).b(), v.b()))) }
                }
                "DeletePropertyStrict" | "DeletePropertySloppy" => pon = Some(Ex::Un(Uni::Delete, r(0, self)?.prop(acc).b())),
                "Add" | "Add_StringConstant_Internalize" => pon = binario(Bin::Suma, self)?, "Sub" => pon = binario(Bin::Resta, self)?, "Mul" => pon = binario(Bin::Mul, self)?, "Div" => pon = binario(Bin::Div, self)?, "Mod" => pon = binario(Bin::Mod, self)?, "Exp" => pon = binario(Bin::Exp, self)?,
                "BitwiseOr" => pon = binario(Bin::O, self)?, "BitwiseXor" => pon = binario(Bin::Xor, self)?, "BitwiseAnd" => pon = binario(Bin::Y, self)?,
                "ShiftLeft" => pon = binario(Bin::Izq, self)?, "ShiftRight" => pon = binario(Bin::Der, self)?, "ShiftRightLogical" => pon = binario(Bin::DerU, self)?,
                "AddSmi" => pon = corto(Bin::Suma), "SubSmi" => pon = corto(Bin::Resta), "MulSmi" => pon = corto(Bin::Mul), "DivSmi" => pon = corto(Bin::Div), "ModSmi" => pon = corto(Bin::Mod), "ExpSmi" => pon = corto(Bin::Exp),
                "BitwiseOrSmi" => pon = corto(Bin::O), "BitwiseXorSmi" => pon = corto(Bin::Xor), "BitwiseAndSmi" => pon = corto(Bin::Y), "ShiftLeftSmi" => pon = corto(Bin::Izq), "ShiftRightSmi" => pon = corto(Bin::Der), "ShiftRightLogicalSmi" => pon = corto(Bin::DerU),
                "Inc" => pon = Some(ay(Ay::Mas1, vec![acc])), "Dec" => pon = Some(ay(Ay::Menos1, vec![acc])), "Negate" => pon = Some(Ex::Un(Uni::Neg, acc.b())), "BitwiseNot" => pon = Some(Ex::Un(Uni::NoBit, acc.b())),
                "ToBooleanLogicalNot" | "LogicalNot" => pon = Some(Ex::Un(Uni::No, acc.b())), "ToBoolean" => pon = Some(Ex::Un(Uni::No, Ex::Un(Uni::No, acc.b()).b())),
                "TypeOf" => pon = Some(Ex::Un(Uni::Typeof, acc.b())),
                "TestEqual" => pon = binario(Bin::Ig, self)?, "TestEqualStrict" | "TestReferenceEqual" => pon = binario(Bin::IgE, self)?,
                "TestLessThan" => pon = binario(Bin::Men, self)?, "TestGreaterThan" => pon = binario(Bin::May, self)?, "TestLessThanOrEqual" => pon = binario(Bin::MenIg, self)?, "TestGreaterThanOrEqual" => pon = binario(Bin::MayIg, self)?,
                "TestInstanceOf" => pon = binario(Bin::InstanceOf, self)?, "TestIn" => pon = binario(Bin::En, self)?,
                "TestUndetectable" => pon = Some(Ex::Bin(Bin::Ig, acc.b(), Ex::Nulo.b())), "TestNull" => pon = Some(Ex::Bin(Bin::IgE, acc.b(), Ex::Nulo.b())), "TestUndefined" => pon = Some(Ex::Bin(Bin::IgE, acc.b(), Ex::Indef.b())),
                "TestTypeOf" => pon = Some(self.tipo(Ex::Un(Uni::Typeof, acc.clone().b()), i.a[0])?),
                "ToName" => { let v = ay(Ay::AClave, vec![acc]); if i.n > 0 { e.regs.remove(&i.a[0]); ops.push(Op::Pon(self.reg(i.a[0])?, v)) } else { pon = Some(v) } }
                "ToNumber" => pon = Some(Ex::Un(Uni::Mas, acc.b())), "ToNumeric" => pon = Some(ay(Ay::ANumero, vec![acc])),
                "ToString" => pon = Some(Ex::Plantilla(vec![cad(""), cad("")], vec![acc])),
                "ToObject" => { let v = if c.ins.get(k).is_some_and(|n| n.op == "ForInEnumerate") { acc } else { Ex::Llama(Ex::Global(cad("Object")).b(), vec![acc]) }; e.regs.remove(&i.a[0]); ops.push(Op::Pon(self.reg(i.a[0])?, v)) }
                "CallAnyReceiver" => { let a = self.regs(lista(i, 1)?, e)?; pon = Some(llama(r(0, self)?, a)?) }
                "CallProperty" => { let a = self.regs(lista(i, 1)?, e)?; pon = Some(llama(r(0, self)?, a)?) }
                "CallProperty0" | "CallProperty1" | "CallProperty2" => { let a = (1..i.n as usize - 1).map(|n| r(n, self)).collect::<Result<Vec<_>, _>>()?; pon = Some(llama(r(0, self)?, a)?) }
                "CallUndefinedReceiver" => { let a = self.regs(lista(i, 1)?, e)?; pon = Some(Ex::LlamaCon(r(0, self)?.b(), Ex::Indef.b(), a)) }
                "CallUndefinedReceiver0" | "CallUndefinedReceiver1" | "CallUndefinedReceiver2" => { let a = (1..i.n as usize - 1).map(|n| r(n, self)).collect::<Result<Vec<_>, _>>()?; pon = Some(Ex::LlamaCon(r(0, self)?.b(), Ex::Indef.b(), a)) }
                "CallWithSpread" => { let a = expande(self.regs(lista(i, 1)?, e)?)?; pon = Some(llama(r(0, self)?, a)?) }
                "Construct" => { let a = self.regs(lista(i, 1)?, e)?; pon = Some(Ex::Nuevo(r(0, self)?.b(), a)) }
                "ConstructWithSpread" => { let a = expande(self.regs(lista(i, 1)?, e)?)?; pon = Some(Ex::Nuevo(r(0, self)?.b(), a)) }
                "ConstructForwardAllArgs" => pon = Some(Ex::Nuevo(r(0, self)?.b(), vec![Ex::Expande(Ex::Args.b())])),
                "CallJSRuntime" => {
                    let mut a = self.regs(lista(i, 1)?, e)?;
                    // Las tres primeras posiciones del contexto no están en la tabla.
                    pon = Some(match (t.contexto.get((i.a[0] as usize).wrapping_sub(3)).copied().unwrap_or("?"), a.len()) {
                        ("reflect_apply", 3) => { let v = a.remove(2); let y = a.remove(1); Ex::LlamaCon(a.remove(0).b(), y.b(), vec![Ex::Expande(v.b())]) }
                        ("reflect_construct", 2 | 3) => { let v = a.remove(1); Ex::Nuevo(a.remove(0).b(), vec![Ex::Expande(v.b())]) }
                        (n, _) => return Err(format!("función interna {n} sin traducir")),
                    });
                }
                "CallRuntime" => pon = self.interna(t.internas.get(i.a[0] as usize).copied().unwrap_or("?"), lista(i, 1)?, e, &mut ops)?,
                "CallRuntimeForPair" => return Err("usa `eval` o `with`: sus nombres no se pueden resolver sin ejecutar".into()),
                "InvokeIntrinsic" => {
                    let a = self.regs(lista(i, 1)?, e)?;
                    let n = t.intrinsecas.get(i.a[0] as usize).copied().unwrap_or("?");
                    let falta = || format!("operación interna {n} incompleta");
                    match n {
                        "AsyncFunctionEnter" | "CreateJSGeneratorObject" => pon = Some(Ex::Interna("%gen")),
                        "GeneratorGetResumeMode" => {
                            // Aquí siempre se sigue: `return` y `throw` los pone quien llama. `yield*` guarda el modo para su vuelta siguiente.
                            let v: Vec<&str> = c.ins[k..].iter().filter(|i| i.op != "Mov").take(3).map(|i| i.op).collect();
                            if !matches!(v[..], ["SwitchOnSmiNoFeedback", ..] | ["Star", "LdaZero", "TestReferenceEqual"]) { return Err("`yield*` en una forma desconocida".into()) }
                            pon = Some(Ex::num(0.0));
                        }
                        "GeneratorClose" => {}
                        "AsyncFunctionResolve" | "AsyncGeneratorResolve" | "AsyncFunctionReject" | "AsyncGeneratorReject" => pon = Some(a.get(1).cloned().ok_or_else(falta)?),
                        "CreateIterResultObject" | "GeneratorYieldResult" => { let v = a.first().cloned().ok_or_else(falta)?; ops.push(Op::Pon(CEDE, v)); pon = Some(Ex::Indef) }
                        n if n.contains("Await") || n.starts_with("AsyncGeneratorYield") => { let v = a.get(1).cloned().ok_or_else(falta)?; ops.push(Op::Pon(CEDE, v)); pon = Some(Ex::Indef) }
                        "CopyDataProperties" => { let o = a.first().cloned().ok_or_else(falta)?; ops.push(Op::Haz(ay(Ay::CopiaProps, a))); pon = Some(o) }
                        "CopyDataPropertiesWithExcludedPropertiesOnStack" => {
                            let mut a = a.into_iter();
                            let o = a.next().ok_or_else(falta)?;
                            pon = Some(ay(Ay::CopiaProps, vec![Ex::Objeto(vec![]), o, Ex::Objeto(a.map(|k| Miembro::Valor(k, Ex::num(0.0))).collect())]));
                        }
                        "CreateAsyncFromSyncIterator" => pon = Some(ay(Ay::DeSinc, a)),
                        "GetImportMetaObject" => pon = Some(Ex::Interna("import.meta")),
                        _ => return Err(format!("operación interna {n} sin traducir")),
                    }
                }
                "GetIterator" => { let o = r(0, self)?; let s = Ex::Global(cad("Symbol")).prop(Ex::Str(cad("iterator"))); pon = Some(ay(Ay::ObjetoEs, vec![Ex::Llama(o.prop(s).b(), vec![]), self.mensaje("SymbolIteratorInvalid", None)])) }
                "CreateRegExpLiteral" => {
                    let Ex::Str(p) = self.cadena(i.a[0])? else { return Err("expresión regular sin texto".into()) };
                    if i.a[2] as u32 & !0x1ff != 0 || i.a[2] & 0x40 != 0 { return Err("opciones de expresión regular desconocidas".into()) }
                    pon = Some(Ex::Regex(p, cad(&[('d', 7), ('g', 0), ('i', 1), ('m', 2), ('s', 5), ('u', 4), ('v', 8), ('y', 3)].iter().filter(|x| i.a[2] >> x.1 & 1 == 1).map(|x| x.0).collect::<String>())));
                }
                "CreateArrayLiteral" => pon = Some(self.matriz(self.con(i.a[0]), e.ctx, 0)?),
                "CreateObjectLiteral" => pon = Some(self.objeto(self.con(i.a[0]), e.ctx, i.a[2] & 16 != 0)?),
                "CreateEmptyArrayLiteral" => pon = Some(Ex::Matriz(vec![])), "CreateEmptyObjectLiteral" => pon = Some(Ex::Objeto(vec![])),
                "CreateArrayFromIterable" => pon = Some(Ex::Matriz(vec![Ex::Expande(acc.b())])),
                "CloneObject" => pon = Some(Ex::Objeto(vec![Miembro::Expande(r(0, self)?)])),
                "GetTemplateObject" => {
                    let Val::Obj(o) = self.con(i.a[0]) else { return Err("plantilla de texto dañada".into()) };
                    let m = &ar.m;
                    let lee = |p: usize| m.matriz(m.pal(o, p)).ok_or("plantilla de texto dañada");
                    let (cr, co) = (lee(1)?, lee(2)?);
                    let mut a = vec![Ex::num(((self.f.obj as u64) << 20 | i.pos as u64) as f64), Ex::Bool(cr == co)];
                    for v in &cr { a.push(self.constante(*v)?) }
                    if cr != co { for v in &co { a.push(self.constante(*v)?) } }
                    pon = Some(ay(Ay::PlantillaDe, a));
                }
                "CreateClosure" => pon = Some(self.func(self.con(i.a[0]), e.ctx)?),
                "CreateMappedArguments" | "CreateUnmappedArguments" => pon = Some(Ex::Args),
                "CreateRestParameter" => pon = Some(Ex::Resto(self.f.formales)),
                "GetSuperConstructor" => { e.regs.remove(&i.a[0]); ops.push(Op::Pon(self.reg(i.a[0])?, SUPER)) }
                "FindNonDefaultConstructorOrConstruct" => {
                    let (a, b) = (i.a[2], i.a[2].wrapping_sub(1));
                    e.regs.remove(&a); e.regs.remove(&b);
                    ops.push(Op::Pon(self.reg(a)?, Ex::Bool(false)));
                    ops.push(Op::Pon(self.reg(b)?, SUPER));
                }
                "ThrowReferenceErrorIfHole" => { let n = self.cadena(i.a[0])?; ops.push(Op::Pon(ACC, ay(Ay::NoVacio, vec![acc, n]))) }
                "ThrowSuperNotCalledIfHole" | "ThrowSuperAlreadyCalledIfNotHole" | "ThrowIfNotSuperConstructor" | "SetPendingMessage" | "IncBlockCounter" | "CollectTypeProfile" | "SwitchOnGeneratorState" => {}
                "Debugger" => ops.push(Op::Depura),
                "ForInEnumerate" => pon = Some(Ex::Indef),
                "ForInPrepare" => {
                    let o = previa.filter(|p| p.op == "ForInEnumerate").ok_or("recorrido de claves en una forma desconocida")?.a[0];
                    let v = ay(Ay::Claves, vec![self.lee(o, e)?]);
                    for j in 0..3 { e.regs.remove(&(i.a[0] - j)); }
                    ops.push(Op::Pon(self.reg(i.a[0].wrapping_sub(2))?, v));
                }
                "ForInNext" => pon = Some(Ex::Var(CLAVE + self.reg(i.a[1])?)),
                "ForInStep" => pon = Some(Ex::num(0.0)),
                "ForInContinue" => {
                    let s = c.ins.get(k).filter(|s| s.op.starts_with("JumpIfFalse")).ok_or("recorrido de claves en una forma desconocida")?;
                    let d = s.salto(&c.constantes).ok_or("salto perdido")??;
                    return self.siguiente_clave(ops, i.a[0], i.a[1], b_de(d)?, b_de(s.fin)?, e);
                }
                "Return" => return Ok((ops, Fin::Ret(acc))),
                "Throw" | "ReThrow" => return Ok((ops, Fin::Lanza(acc))),
                "Abort" => return Ok((ops, Fin::Nada)),
                "SuspendGenerator" => {
                    // Lo que se entrega sin envolver es el resultado de otro iterador.
                    let da = c.ins[..k - 1].iter().rev().find(|p| p.op != "Mov").filter(|p| p.op == "InvokeIntrinsic").map_or("", |p| ar_intr(ar, p));
                    if matches!(self.reanuda.get(&i.fin), Some(Some(_))) && !matches!(da, "CreateIterResultObject" | "GeneratorYieldResult") && !da.contains("Await") && !da.starts_with("AsyncGeneratorYield") { return Err("`yield*` en una forma desconocida".into()) }
                    return Ok((ops, sigue));
                }
                "ResumeGenerator" => pon = Some(match self.reanuda.get(&i.pos) { Some(Some(true)) => Ex::Await(Ex::Var(CEDE).b()), Some(Some(false)) => Ex::Yield(Ex::Var(CEDE).b()), Some(None) => Ex::Indef, None => return Err("reanudación sin suspensión".into()) }),
                "SwitchOnSmiNoFeedback" => {
                    let v = i.casos(&c.constantes)?.into_iter().map(|(v, p)| Ok((Ex::num(v as f64), b_de(p)?))).collect::<Result<Vec<_>, String>>()?;
                    let Fin::Salta(d) = sigue else { return Err("tabla de saltos al final".into()) };
                    return Ok((ops, Fin::Elige(acc, v, d)));
                }
                "Jump" | "JumpConstant" | "JumpLoop" => { let d = i.salto(&c.constantes).ok_or("salto perdido")??; return Ok((ops, Fin::Salta(b_de(d)?))) }
                _ if op.starts_with("JumpIf") => {
                    let d = b_de(i.salto(&c.constantes).ok_or("salto perdido")??)?;
                    let Fin::Salta(s) = sigue else { return Err("el código termina en un salto condicional".into()) };
                    let ig = |b: Bin, x: Ex| Ex::Bin(b, Ex::Var(ACC).b(), x.b());
                    let sig = c.ins.get(k);
                    let q = op.trim_end_matches("Constant");
                    if q == "JumpIfForInDone" { return self.siguiente_clave(ops, i.a[1], i.a[2], d, s, e) }
                    // El recorrido de claves ya salta los valores sin claves, y la clave siguiente nunca falta.
                    if q == "JumpIfUndefinedOrNull" && sig.is_some_and(|x| x.op == "ToObject") && c.ins.get(k + 1).is_some_and(|x| x.op == "ForInEnumerate") { return Ok((ops, Fin::Salta(s))) }
                    if q == "JumpIfUndefined" && previa.is_some_and(|p| p.op == "ForInNext") { return Ok((ops, Fin::Salta(s))) }
                    // Comprobaciones que hace la sintaxis de `class`.
                    if q == "JumpIfFalse" && sig.is_some_and(|x| x.op == "CallRuntime" && t.internas.get(x.a[0] as usize) == Some(&"ThrowStaticPrototypeError")) { return Ok((ops, Fin::Salta(d))) }
                    if q == "JumpIfTrue" && self.marca_estatica(k) { return Ok((ops, Fin::Salta(d))) }
                    let x = match q {
                        "JumpIfToBooleanTrue" | "JumpIfTrue" => acc,
                        "JumpIfToBooleanFalse" | "JumpIfFalse" => return Ok((ops, Fin::Si(acc, s, d))),
                        "JumpIfNull" => ig(Bin::IgE, Ex::Nulo), "JumpIfNotNull" => ig(Bin::NoIgE, Ex::Nulo),
                        "JumpIfUndefined" => ig(Bin::IgE, Ex::Indef), "JumpIfNotUndefined" => ig(Bin::NoIgE, Ex::Indef),
                        "JumpIfUndefinedOrNull" => ig(Bin::Ig, Ex::Nulo),
                        "JumpIfJSReceiver" => Ex::Bin(Bin::IgE, Ex::Llama(Ex::Global(cad("Object")).b(), vec![acc.clone()]).b(), acc.b()),
                        _ => return Err(format!("salto {} sin traducir", i.op)),
                    };
                    return Ok((ops, Fin::Si(x, d, s)));
                }
                _ => return Err(format!("instrucción {} sin traducir", i.op)),
            }
            if let Some(x) = pon { match x { Ex::Entorno(a) => e.acc = Some(a), x => { e.acc = None; ops.push(Op::Pon(ACC, x)) } } }
            else if matches!(op, "ThrowReferenceErrorIfHole") { e.acc = None }
        }
        Ok((ops, sigue))
    }

    /// `if (o !== Clase) throw new TypeError(…)` delante de un miembro privado estático.
    fn marca_estatica(&self, k: usize) -> bool {
        let t = self.ar.m.t;
        let Some(n) = t.mensajes.iter().position(|m| m.0 == "InvalidPrivateBrandStatic") else { return false };
        let i = &self.c.ins;
        matches!(i.get(k), Some(x) if x.op == "LdaSmi" && x.a[0] == n as i32) && i.get(k + 1..k + 8).is_some_and(|v| v.iter().any(|x| x.op == "CallRuntime" && t.internas.get(x.a[0] as usize) == Some(&"NewTypeError")))
    }

    fn siguiente_clave(&self, mut ops: Vec<Op>, i: i32, n: i32, sale: u32, sigue: u32, e: &Estado) -> Result<(Vec<Op>, Fin), String> {
        let k = CLAVE + self.reg(i)?;
        ops.push(Op::Pon(k, Ex::Ayuda(Ay::SiguienteClave, vec![self.lee(n, e)?])));
        Ok((ops, Fin::Si(Ex::Bin(Bin::IgE, Ex::Var(k).b(), Ex::Indef.b()), sale, sigue)))
    }

    fn regs(&self, v: Vec<i32>, e: &Estado) -> Result<Vec<Ex>, String> { v.into_iter().map(|r| self.lee(r, e)).collect() }

    fn tipo(&self, x: Ex, k: i32) -> Result<Ex, String> {
        let n = self.ar.m.t.typeof_.get(k as usize).copied().unwrap_or("Other");
        let n: &'static str = match n { "Number" => "number", "String" => "string", "Symbol" => "symbol", "Boolean" => "boolean", "BigInt" => "bigint", "Undefined" => "undefined", "Function" => "function", "Object" => "object", _ => return Ok(Ex::Bool(false)) };
        Ok(Ex::Bin(Bin::IgE, x.b(), Ex::Str(cad(n)).b()))
    }

    fn interna(&self, n: &str, l: Vec<i32>, e: &Estado, ops: &mut Vec<Op>) -> Result<Option<Ex>, String> {
        let mut a = self.regs(l, e)?;
        let ay = |k: Ay, v: Vec<Ex>| Some(Ex::Ayuda(k, v));
        let nulo = |x: Ex| if x == Ex::Nulo { Ex::Indef } else { x };
        let lanza = |m: Ex| Ok(ay(Ay::ErrorTipo, vec![m]));
        Ok(match (n, a.len()) {
            ("DeclareGlobals", _) => {
                // La lista va siempre en la constante que se cargó justo antes.
                let v = self.c.ins.iter().take(12).find(|i| i.op == "LdaConstant").map(|i| self.con(i.a[0])).ok_or("declaraciones perdidas")?;
                let m = &self.ar.m;
                let mut fs = vec![];
                for x in m.matriz(v).ok_or("declaraciones dañadas")? {
                    if let Some(s) = m.cadena(x) { ops.push(Op::Haz(Ex::Ayuda(Ay::SinIniciar, vec![Ex::Str(s)]))); continue }
                    if Memoria::smi(x).is_some() { continue }
                    let f = self.func(x, e.ctx)?;
                    let Ex::Func(g, _) = &f else { continue };
                    let s = Ex::Str(self.ar.funciones[*g as usize].nombre.clone());
                    ops.push(Op::Haz(Ex::Ayuda(Ay::SinIniciar, vec![s.clone()])));
                    fs.push(Op::Haz(Ex::Asigna(Ex::ObjGlobal.prop(s).b(), f.b())));
                }
                ops.extend(fs);
                None
            }
            ("DefineClass", 3..) => { a[0] = Ex::Entorno(e.ctx); ay(Ay::DefClase, a) }
            ("CreatePrivateNameSymbol" | "CreatePrivateBrandSymbol", _) => Some(Ex::Interna("%privado")),
            ("CreatePrivateAccessors", 2) => ay(Ay::PrivPar, a),
            ("AddPrivateBrand", _) => Some(Ex::Este),
            ("LoadPrivateGetter", 1) => ay(Ay::PrivGet, a),
            ("LoadPrivateSetter", 1) => ay(Ay::PrivSet, a),
            ("DefineAccessorPropertyUnchecked", 5) => { a.pop(); let s = nulo(a.remove(3)); let g = nulo(a.remove(2)); a.push(g); a.push(s); ops.push(Op::Haz(Ex::Ayuda(Ay::Accesor, a))); None }
            ("DefineGetterPropertyUnchecked", 4) => { a.pop(); a.push(Ex::Indef); ops.push(Op::Haz(Ex::Ayuda(Ay::Accesor, a))); None }
            ("DefineSetterPropertyUnchecked", 4) => { a.pop(); a.insert(2, Ex::Indef); ops.push(Op::Haz(Ex::Ayuda(Ay::Accesor, a))); None }
            ("InternalSetPrototype", 2) => { ops.push(Op::Haz(Ex::Ayuda(Ay::PonPadre, a))); None }
            ("SetFunctionName", 2) => ay(Ay::NombraFn, a),
            ("LoadFromSuper" | "LoadKeyedFromSuper", 3) => Some(Ex::SuperProp(a.remove(2).b())),
            ("StoreToSuper" | "StoreKeyedToSuper", 4) => { let v = a.remove(3); Some(Ex::Asigna(Ex::SuperProp(a.remove(2).b()).b(), v.b())) }
            ("DynamicImportCall", 2) => Some(Ex::Llama(Ex::Interna("import").b(), vec![a.remove(1)])),
// Desde la 13 el segundo es la fase; su valor se mira al final, cuando ya no está en un registro.
            ("DynamicImportCall", 3 | 4) if self.ar.m.t.version[0] >= 13 => { a.remove(0); if a.len() == 2 { a.push(Ex::Indef) } Some(Ex::Llama(Ex::Interna("import").b(), a)) }
            ("DynamicImportCall", 3) => { a.remove(0); Some(Ex::Llama(Ex::Interna("import").b(), a)) }
            ("NewTypeError" | "NewError" | "NewReferenceError", 1..) => {
                // El número de mensaje se cargó como constante en el registro.
                let k = ops.iter().rev().filter_map(|o| if let Op::Pon(_, Ex::Num(Real(k))) = o { Some(*k as usize) } else { None }).next().ok_or("mensaje de error desconocido")?;
                let t = self.ar.m.t.mensajes.get(k).ok_or("mensaje de error desconocido")?.1;
                Some(Ex::Nuevo(Ex::Global(cad(if n == "NewTypeError" { "TypeError" } else if n == "NewError" { "Error" } else { "ReferenceError" })).b(), vec![texto(t, a.get(1).cloned())]))
            }
            ("ThrowConstAssignError", _) => return lanza(self.mensaje("ConstAssign", None)),
            ("ThrowIteratorResultNotAnObject", 1) => return lanza(self.mensaje("IteratorResultNotAnObject", Some(a.remove(0)))),
            ("ThrowSymbolIteratorInvalid", _) => return lanza(self.mensaje("SymbolIteratorInvalid", None)),
            ("ThrowSymbolAsyncIteratorInvalid", _) => return lanza(self.mensaje("SymbolAsyncIteratorInvalid", None)),
            ("ThrowThrowMethodMissing", _) => return lanza(self.mensaje("ThrowMethodMissing", None)),
            ("ThrowStaticPrototypeError", _) => return lanza(self.mensaje("StaticPrototype", None)),
            ("ThrowPatternAssignmentNonCoercible", 1) => { let v = a.remove(0); return lanza(Ex::Plantilla(vec![cad("Cannot destructure '"), cad("' as it is undefined.")], vec![v])) }
            (n, _) if n.contains("Eval") || n.contains("Lookup") => return Err("usa `eval` o `with`: sus nombres no se pueden resolver sin ejecutar".into()),
            (n, _) => return Err(format!("función interna {n} sin traducir")),
        })
    }
}

fn ar_intr(ar: &Archivo, i: &Instr) -> &'static str { ar.m.t.intrinsecas.get(i.a[0] as usize).copied().unwrap_or("") }

fn llama(f: Ex, mut a: Vec<Ex>) -> Result<Ex, String> {
    if a.is_empty() { return Err("llamada sin `this`".into()) }
    let t = a.remove(0);
    Ok(Ex::LlamaCon(f.b(), t.b(), a))
}

/// El último argumento se expande.
fn expande(mut a: Vec<Ex>) -> Result<Vec<Ex>, String> {
    let u = a.pop().ok_or("llamada sin argumentos que expandir")?;
    a.push(Ex::Expande(u.b()));
    Ok(a)
}
