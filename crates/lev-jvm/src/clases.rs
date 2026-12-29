//! De una clase del modelo a su declaración en Java, con sus miembros y clases anidadas.
use crate::ast::*;
use crate::decl::ident;
use crate::emisor::*;
use crate::ir::Op;
use crate::metodo::*;
use crate::modelo::*;
use crate::mundo::completar;
use crate::ssa::Var;
use crate::tipador::Tip;
use crate::tipos::*;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const MAX_PROF: u32 = 24;
const MAX_REPETIDOS: usize = 20_000;
/// Nombre visible de `$assertionsDisabled`, que el compilador se reserva.
pub const ASERCIONES: &str = "aserciones$desactivadas";

/// Una clase de nivel superior con todo lo que lleva dentro.
pub struct Unidad<'b> {
    pub cx: Ctx<'b>,
    /// Clase interna → (contenedora, nombre simple), de los atributos de la entrada.
    pub anidadas: &'b HashMap<Nom, (Nom, Nom)>,
    pub raiz: Nom,
    pub total: AtomicUsize,
    pub fallidos: AtomicUsize,
    pub dudas: AtomicUsize,
    /// Hace falta el método auxiliar de `RELANZAR`.
    pub relanza: std::sync::atomic::AtomicBool,
    /// Clases locales y anónimas ya escritas.
    pub escritas: Mutex<HashSet<Nom>>,
    /// Clases que se están escribiendo, de fuera adentro.
    pub abiertas: Mutex<Vec<Nom>>,
    /// Métodos de clases escritas más de una vez.
    pub repetidos: AtomicUsize,
}

/// Supertipo que se escribe en `new X() { … }`.
pub fn supertipo_anonima(k: &Clase) -> (Tipo, bool) {
    let f = k.firma.as_ref().and_then(|s| firma_clase(s));
    if let Some(i) = k.interfaces.first() {
        let t = f.and_then(|f| f.interfaces.first().cloned()).unwrap_or_else(|| Tipo::clase(i));
        return (t, true);
    }
    let t = f.and_then(|f| f.superc).or_else(|| k.superc.as_ref().map(|s| Tipo::clase(s))).unwrap_or_else(Tipo::objeto);
    (t, false)
}

fn sangria(o: &mut String, n: usize) {
    o.push('\n');
    for _ in 0..n {
        o.push_str("    ");
    }
}

/// Resultado de decompilar el cuerpo de un método.
type Cuerpo1 = Result<(Vec<S>, Vec<Var>), String>;

impl<'b> Unidad<'b> {
    pub fn simple(&self, n: &str) -> String {
        if let Some(c) = self.cx.clases.get(n) {
            if let Some(s) = c.info_interna().and_then(|i| i.simple.clone()) {
                return ident(&s);
            }
        }
        if let Some((_, s)) = self.anidadas.get(n) {
            return ident(s);
        }
        if let Some(e) = self.cx.mundo.clase(n).and_then(|c| c.externa.clone()) {
            return ident(&e.1);
        }
        ident(n.rsplit('/').next().unwrap_or(n))
    }

    /// Límites de las variables de tipo visibles desde una clase.
    fn limites(&self, c: &Clase, m: &mut HashMap<Nom, Tipo>, prof: u32) {
        if prof > 20 {
            return;
        }
        let f = c.firma.as_ref().and_then(|s| firma_clase(s)).unwrap_or_default();
        for p in f.params {
            m.entry(p.nombre).or_insert_with(|| p.limites.into_iter().next().unwrap_or_else(Tipo::objeto));
        }
        if let Some((e, me)) = &c.encierra {
            if let Some(k) = self.cx.clases.get(e) {
                if let Some(x) = me.as_ref().and_then(|(n, d)| k.metodo(n, d)).and_then(|x| x.firma.as_ref()).and_then(|s| firma_metodo(s)) {
                    for p in x.params {
                        m.entry(p.nombre).or_insert_with(|| p.limites.into_iter().next().unwrap_or_else(Tipo::objeto));
                    }
                }
                self.limites(k, m, prof + 1);
            }
        } else if let Some(e) = c.info_interna().filter(|i| i.acceso & (acc::STATIC | acc::INTERFACE) == 0).and_then(|i| i.externa.clone()) {
            if let Some(k) = self.cx.clases.get(&e) {
                self.limites(k, m, prof + 1);
            }
        }
    }

    fn contexto(&self, c: &Clase) -> Vec<Nom> {
        let mut v = vec![c.nombre.0.clone()];
        let mut k = Some(c);
        while let Some(x) = k {
            let e = x.encierra.as_ref().map(|e| e.0.clone()).or_else(|| x.info_interna().and_then(|i| i.externa.clone()));
            let Some(e) = e else { break };
            if v.contains(&e) || v.len() > 40 {
                break;
            }
            k = self.cx.clases.get(&e).copied();
            v.push(e);
        }
        v
    }

    fn tipador<'v>(&'v self, c: &Clase, vars: &'v mut Vec<Var>, extra: &[ParamTipo], ret: Tipo) -> Tip<'v> {
        let mut l = HashMap::new();
        for p in extra {
            l.insert(p.nombre.clone(), p.limites.first().cloned().unwrap_or_else(Tipo::objeto));
        }
        self.limites(c, &mut l, 0);
        let este = self.cx.mundo.clase(&c.nombre).map(|i| i.tipo_propio()).unwrap_or_else(|| Tipo::clase(&c.nombre));
        Tip::nuevo(self.cx.mundo, vars, este, self.contexto(c), l, ret)
    }

    fn escrita(&self, n: &Nom) -> bool {
        self.escritas.lock().is_ok_and(|mut e| !e.insert(n.clone()))
    }

    /// Declaración completa, con la sangría pedida al principio de cada línea menos la primera.
    pub fn declarar_clase(&self, c: &Clase, capt: &Capturas, fuera: &HashSet<String>, ind: usize, prof: u32) -> String {
        let mut o = String::new();
        self.escrita(&c.nombre);
        let info = c.info_interna();
        let acceso = info.map(|i| i.acceso | c.acceso & (acc::ANNOTATION | acc::ENUM)).unwrap_or(c.acceso);
        let f = c.firma.as_ref().and_then(|s| firma_clase(s));
        self.de_kotlin(&c.kotlin_decl, &mut o, ind);
        self.anotaciones(&c.anots, &mut o, ind);
        if c.obsoleta && !c.anots.iter().any(|a| a.tipo.es_clase("java/lang/Deprecated")) {
            o.push_str("/** @deprecated */");
            sangria(&mut o, ind);
        }
        let local = c.encierra.is_some();
        // Al final del archivo, junto a la clase principal, no puede ser pública ni estática.
        let acceso = if ind == 0 && c.nombre.0 != self.raiz { acceso & !(acc::PUBLIC | acc::PROTECTED | acc::PRIVATE | acc::STATIC) } else { acceso };
        for (b, s) in [(acc::PUBLIC, "public "), (acc::PROTECTED, "protected "), (acc::PRIVATE, "private ")] {
            if acceso & b != 0 {
                o.push_str(s);
            }
        }
        let (enu, reg) = (c.es_enum(), c.es_registro());
        let interfaz = c.es(acc::INTERFACE);
        if acceso & acc::STATIC != 0 && !enu && !reg && !interfaz && !local {
            o.push_str("static ");
        }
        if !interfaz && !enu && acceso & acc::ABSTRACT != 0 {
            o.push_str("abstract ");
        }
        if !enu && !reg && acceso & acc::FINAL != 0 {
            o.push_str("final ");
        }
        if !c.permitidas.is_empty() && !enu {
            o.push_str("sealed ");
        } else if !enu && !reg && acceso & acc::FINAL == 0 && !local {
            let sup = c.superc.iter().chain(&c.interfaces);
            if sup.into_iter().filter_map(|s| self.cx.mundo.clase(s)).any(|s| s.permitidas.contains(&c.nombre.0)) {
                o.push_str("non-sealed ");
            }
        }
        o.push_str(if c.es(acc::ANNOTATION) {
            "@interface "
        } else if interfaz {
            "interface "
        } else if enu {
            "enum "
        } else if reg {
            "record "
        } else {
            "class "
        });
        o.push_str(&self.simple(&c.nombre));
        if let Some(f) = &f {
            params_tipo(&f.params, &mut o);
        }
        if let (true, Some(cs)) = (reg, &c.componentes) {
            o.push('(');
            let varargs = c.metodos.iter().any(|m| &*m.nombre == "<init>" && m.es(acc::VARARGS) && m.tipo.args.len() == cs.len());
            for (i, k) in cs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                for a in &k.anots {
                    self.anotacion(a, &mut o);
                    o.push(' ');
                }
                let t = k.firma.as_ref().and_then(|s| tipo_desc(s)).unwrap_or_else(|| k.desc.clone());
                tipo_param(&t, varargs && i + 1 == cs.len(), &mut o);
                o.push(' ');
                o.push_str(&ident(&k.nombre));
            }
            o.push(')');
        }
        let sup = f.as_ref().and_then(|f| f.superc.clone()).or_else(|| c.superc.as_ref().map(|s| Tipo::clase(s)));
        if let Some(s) = sup.filter(|s| !s.es_objeto() && !enu && !reg && !interfaz) {
            o.push_str(" extends ");
            tipo(&s, &mut o);
        }
        let ifs: Vec<Tipo> = match &f {
            Some(f) if f.interfaces.len() == c.interfaces.len() => f.interfaces.clone(),
            _ => c.interfaces.iter().map(|s| Tipo::clase(s)).collect(),
        };
        if !ifs.is_empty() && !c.es(acc::ANNOTATION) {
            o.push_str(if interfaz { " extends " } else { " implements " });
            for (i, t) in ifs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                tipo(t, &mut o);
            }
        }
        if !c.permitidas.is_empty() && !enu {
            // Si todas están en el mismo archivo la cláusula es opcional.
            let mismas = c.permitidas.iter().all(|p| self.contexto_de(p) == self.raiz);
            if !mismas {
                o.push_str(" permits ");
                for (i, p) in c.permitidas.iter().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    clase_marca(p, &mut o);
                }
            }
        }
        o.push(' ');
        o.push_str(&self.cuerpo_clase(c, capt, fuera, ind, prof));
        o
    }

    fn contexto_de(&self, n: &Nom) -> Nom {
        let mut n = n.clone();
        for _ in 0..40 {
            match self.anidadas.get(&n) {
                Some((e, _)) if *e != n => n = e.clone(),
                _ => break,
            }
        }
        n
    }

    /// `{ … }` con los miembros.
    pub fn cuerpo_clase(&self, c: &Clase, capt: &Capturas, fuera: &HashSet<String>, ind: usize, prof: u32) -> String {
        if prof > MAX_PROF {
            self.cx.nota(format!("{}: clases demasiado anidadas, no se muestra", c.nombre.0));
            return "{ /* clases demasiado anidadas */ }".into();
        }
        // Una anónima dentro de un `finally` sale en cada copia; más allá de eso, la entrada está manipulada.
        if self.escrita(&c.nombre) && self.repetidos.fetch_add(1 + c.metodos.len(), Ordering::Relaxed) > MAX_REPETIDOS {
            self.cx.nota(format!("{}: clase repetida demasiadas veces, no se muestra", c.nombre.0));
            return "{ /* clase repetida demasiadas veces */ }".into();
        }
        if let Ok(mut a) = self.abiertas.lock() {
            a.push(c.nombre.0.clone());
        }
        let o = self.miembros(c, capt, fuera, ind, prof);
        if let Ok(mut a) = self.abiertas.lock() {
            a.pop();
        }
        o
    }

    /// ¿Se está escribiendo ya esta clase? Entonces no puede volver a escribirse dentro de sí misma.
    pub fn abierta(&self, n: &Nom) -> bool {
        self.abiertas.lock().is_ok_and(|a| a.contains(n))
    }

    fn miembros(&self, c: &Clase, capt: &Capturas, fuera: &HashSet<String>, ind: usize, prof: u32) -> String {
        let anonima = c.encierra.is_some() && c.info_interna().is_none_or(|i| i.simple.is_none());
        let (enu, reg) = (c.es_enum(), c.es_registro());
        // Los nombres exteriores no deben quedar tapados dentro de clases locales.
        let reservados: HashSet<String> = if c.encierra.is_some() { capt.values().map(|x| x.0.clone()).collect() } else { HashSet::new() };
        // Métodos en paralelo; los sintéticos solo si nadie los integró.
        let normales: Vec<usize> = (0..c.metodos.len()).filter(|i| !self.omitir(c, &c.metodos[*i], false)).collect();
        let decompilar = |i: &usize| -> (usize, Cuerpo1) { (*i, self.metodo(c, &c.metodos[*i], &reservados, capt)) };
        let mut hechos: BTreeMap<usize, Cuerpo1> = if normales.len() > 8 { normales.par_iter().map(decompilar).collect() } else { normales.iter().map(decompilar).collect() };

        let mut inits: HashMap<usize, (E, Rc<Vec<Var>>)> = HashMap::new();
        // Bloques de inicialización: detrás de qué campo van, si son estáticos y su contenido.
        let mut bloques: Vec<(Option<usize>, bool, Vec<S>, Rc<Vec<Var>>)> = vec![];
        let mut constantes: Vec<(usize, E, Rc<Vec<Var>>)> = vec![];

        // Inicialización estática.
        if let Some(i) = c.metodos.iter().position(|m| &*m.nombre == "<clinit>") {
            if let Some(Ok((v, vars))) = hechos.remove(&i).map(|r| r.inspect_err(|e| self.fallo(c, &c.metodos[i], e))) {
                let vars = Rc::new(vars);
                self.repartir(c, v, &vars, true, &mut inits, &mut bloques, &mut constantes);
            } else {
                let mut v = vec![S::Nota("<clinit> no recuperado:".into())];
                v.extend(self.desensamblado(&c.metodos[i]).into_iter().map(S::Nota));
                bloques.push((None, true, v, Rc::new(vec![])));
            }
        }
        // Inicialización de instancia: prefijo común de los constructores que llaman a super.
        if !reg && !c.es(acc::INTERFACE) {
            self.iniciales(c, &mut hechos, anonima, &mut inits, &mut bloques);
        }

        // Un `assert` que no se reconoció sigue leyendo su bandera.
        let mut bandera = false;
        let mut mira = |e: &E| bandera |= matches!(e, E::Campo(None, f) if &*f.nombre == "$assertionsDisabled" && f.clase == c.nombre.0);
        hechos.values().flatten().for_each(|(v, _)| v.iter().for_each(|s| s.todo_e(&mut mira)));
        bloques.iter().for_each(|b| b.2.iter().for_each(|s| s.todo_e(&mut mira)));
        inits.values().for_each(|e| e.0.todo(&mut mira));

        let mut o = String::from("{\u{3}");
        o.push_str(&c.nombre);
        o.push('\u{4}');
        let ind = ind + 1;
        let mut algo = false;
        // Constantes de enumeración.
        if enu {
            constantes.sort_by_key(|k| k.0);
            let n = constantes.len();
            for (j, (i, e, vars)) in constantes.iter().enumerate() {
                sangria(&mut o, ind);
                self.anotaciones(&c.campos[*i].anots, &mut o, ind);
                o.push_str(&ident(&c.campos[*i].nombre));
                if let E::Crear(k) = e {
                    let mut p = Em::nuevo(self, c, vars, capt, fuera, ind, prof);
                    p.adelante = 0;
                    let propios = if k.args.is_empty() { self.args_constante(c, k) } else { vec![] };
                    let args = if k.args.is_empty() { &propios } else { &k.args };
                    if !args.is_empty() {
                        for (a, x) in args.iter().enumerate() {
                            p.o.push_str(if a == 0 { "(" } else { ", " });
                            p.expr(x, 0);
                        }
                        p.o.push(')');
                    }
                    o.push_str(&p.o);
                    if let Some(n) = k.m.clase.nombre_clase().filter(|n| **n != c.nombre.0) {
                        if let Some(b) = self.cx.clases.get(n) {
                            if self.abierta(n) {
                                self.cx.nota(format!("{n}: cuerpo de constante dentro de sí mismo, no se muestra"));
                            } else {
                                o.push(' ');
                                o.push_str(&self.cuerpo_clase(b, capt, fuera, ind, prof + 1));
                            }
                        }
                    }
                }
                o.push(if j + 1 < n { ',' } else { ';' });
            }
            if n == 0 {
                sangria(&mut o, ind);
                o.push(';');
            }
            algo = true;
        }
        // Los campos sin inicializador van antes del bloque que los asigna.
        for b in &mut bloques {
            while let Some(i) = Some(b.0.map_or(0, |x| x + 1)).filter(|i| *i < c.campos.len() && !inits.contains_key(i)) {
                b.0 = Some(i);
            }
        }
        // Campos e inicializadores en su orden.
        let escribe_bloques = |tras: Option<usize>, o: &mut String| {
            for (_, est, v, vars) in bloques.iter().filter(|b| b.0 == tras) {
                sangria(o, ind);
                let mut p = Em::nuevo(self, c, vars, capt, fuera, ind, prof);
                p.en_clinit = *est;
                p.adelante = tras.map_or(0, |t| t + 1);
                if *est {
                    p.o.push_str("static ");
                }
                p.bloque(v);
                o.push_str(&p.o);
            }
        };
        if bloques.iter().any(|b| b.0.is_none()) {
            escribe_bloques(None, &mut o);
            algo = true;
        }
        for (i, f) in c.campos.iter().enumerate() {
            let asercion = bandera && &*f.nombre == "$assertionsDisabled";
            if f.es(acc::SYNTHETIC) && !self.campo_visible(f) && !asercion || enu && f.es(acc::ENUM) || reg && !f.es(acc::STATIC) {
                escribe_bloques(Some(i), &mut o);
                continue;
            }
            algo = true;
            sangria(&mut o, ind);
            self.de_kotlin(&f.kotlin, &mut o, ind);
            self.anotaciones(&f.anots, &mut o, ind);
            if !c.es(acc::INTERFACE) {
                for (b, s) in [
                    (acc::PUBLIC, "public "),
                    (acc::PROTECTED, "protected "),
                    (acc::PRIVATE, "private "),
                    (acc::STATIC, "static "),
                    (acc::FINAL, "final "),
                    (acc::TRANSIENT, "transient "),
                    (acc::VOLATILE, "volatile "),
                ] {
                    if f.es(b) {
                        o.push_str(s);
                    }
                }
            }
            let t = f.firma.as_ref().and_then(|s| tipo_desc(s)).unwrap_or_else(|| f.desc.clone());
            tipo(&t, &mut o);
            o.push(' ');
            o.push_str(if asercion { ASERCIONES } else { "" });
            if !asercion {
                o.push_str(&ident(&f.nombre));
            }
            if asercion {
                o.push_str(" = !");
                clase_marca(&c.nombre, &mut o);
                o.push_str(".class.desiredAssertionStatus()");
            } else if let Some(v) = &f.valor {
                o.push_str(" = ");
                o.push_str(&constante(v, &f.desc));
            } else if let Some((e, vars)) = inits.get(&i) {
                let mut p = Em::nuevo(self, c, vars, capt, fuera, ind, prof);
                p.en_clinit = f.es(acc::STATIC);
                p.adelante = i;
                p.o.push_str(" = ");
                p.expr(e, 0);
                o.push_str(&p.o);
            }
            o.push(';');
            escribe_bloques(Some(i), &mut o);
        }
        // Métodos.
        for (i, m) in c.metodos.iter().enumerate() {
            let Some(r) = hechos.remove(&i) else { continue };
            if self.metodo_implicito(c, m, &r) {
                continue;
            }
            if algo {
                o.push('\n');
            }
            algo = true;
            sangria(&mut o, ind);
            self.escribir_metodo(c, m, r, capt, fuera, ind, prof, &mut o);
        }
        // Clases miembro.
        let mut vistas: HashSet<&Nom> = HashSet::new();
        for i in c.internas.iter().filter(|i| i.externa.as_ref() == Some(&c.nombre.0) && i.simple.is_some()) {
            let Some(k) = self.cx.clases.get(&i.nombre) else { continue };
            if !vistas.insert(&i.nombre) || i.acceso & acc::SYNTHETIC != 0 || k.nombre == c.nombre {
                continue;
            }
            if self.escrita(&i.nombre) {
                continue;
            }
            if algo {
                o.push('\n');
            }
            algo = true;
            sangria(&mut o, ind);
            o.push_str(&self.declarar_clase(k, &HashMap::new(), &HashSet::new(), ind, prof + 1));
        }
        // Sintéticos que nadie integró. Uno conservado puede llamar a otros.
        let mut vistos: HashSet<usize> = normales.iter().copied().collect();
        for _ in 0..4 {
            let resto: Vec<usize> = (0..c.metodos.len()).filter(|i| !vistos.contains(i) && !self.omitir(c, &c.metodos[*i], true)).collect();
            if resto.is_empty() {
                break;
            }
            for i in resto {
                vistos.insert(i);
                let r = decompilar(&i).1;
                if algo {
                    o.push('\n');
                }
                algo = true;
                sangria(&mut o, ind);
                self.escribir_metodo(c, &c.metodos[i], r, capt, fuera, ind, prof, &mut o);
            }
        }
        if c.nombre.0 == self.raiz && self.relanza.load(Ordering::Relaxed) {
            self.cx.nota(format!("{}: el bytecode lanza excepciones comprobadas sin declararlas; se hace con el método auxiliar {}", c.nombre.0, crate::tipador::RELANZAR));
            if algo {
                o.push('\n');
            }
            algo = true;
            sangria(&mut o, ind);
            o.push_str("// Añadido por el decompilador.");
            sangria(&mut o, ind);
            o.push_str("@SuppressWarnings(\"unchecked\")");
            sangria(&mut o, ind);
            o.push_str(&format!("static <E extends Throwable> E {}(Throwable t) throws E {{", crate::tipador::RELANZAR));
            sangria(&mut o, ind + 1);
            o.push_str("throw (E) t;");
            sangria(&mut o, ind);
            o.push('}');
        }
        if algo {
            sangria(&mut o, ind - 1);
        }
        o.push_str("\u{5}}");
        o
    }

    fn campo_visible(&self, f: &Campo) -> bool {
        // Solo se ocultan los campos sintéticos de formas conocidas.
        !(es_this(&f.nombre) || f.nombre.starts_with("val$") || &*f.nombre == "$assertionsDisabled" || &*f.nombre == "$VALUES" || &*f.nombre == "ENUM$VALUES" || f.nombre.starts_with("$SwitchMap$"))
    }

    fn fallo(&self, c: &Clase, m: &Metodo, e: &str) {
        self.fallidos.fetch_add(1, Ordering::Relaxed);
        self.cx.nota(format!("{}.{}{}: no recuperado ({e}); se muestra desensamblado", c.nombre.0, m.nombre, m.desc));
    }

    fn desensamblado(&self, m: &Metodo) -> Vec<String> {
        // Sin secuencias `\u`, que Java interpretaría incluso en comentarios.
        let v = match &m.cuerpo {
            Cuerpo::Jvm(c) => crate::jvm::desensamblar(c),
            Cuerpo::Dex(c) => crate::dex::desensamblar(c),
            Cuerpo::Malo(e) => vec![format!("código ilegible: {e}")],
            Cuerpo::Nada => vec![],
        };
        v.into_iter().map(|s| s.replace('\\', "/").replace(|c: char| c.is_control(), " ")).collect()
    }

    /// Métodos que no se decompilan por separado.
    fn omitir(&self, c: &Clase, m: &Metodo, tarde: bool) -> bool {
        if &*m.nombre == "<clinit>" {
            return tarde;
        }
        // En DEX los accesos entre clases anidadas son puentes estáticos.
        if m.es(acc::BRIDGE) && m.es(acc::SYNTHETIC) && !m.es(acc::STATIC) {
            return true;
        }
        if c.es_enum() {
            let n = c.nombre.0.clone();
            if &*m.nombre == "values" && m.tipo.args.is_empty() || &*m.nombre == "valueOf" && m.desc.starts_with("(Ljava/lang/String;)") || &*m.nombre == "$values" && m.tipo.ret.elem().and_then(|t| t.nombre_clase()) == Some(&n) {
                return true;
            }
        }
        if &*m.nombre == "$deserializeLambda$" {
            return true;
        }
        if m.es(acc::SYNTHETIC) {
            if &*m.nombre == "<init>" {
                // En una clase sintética de D8 también lo es el único constructor.
                return !(c.dex && c.es(acc::SYNTHETIC));
            }
            return !tarde || self.cx.usado(&c.nombre, &m.nombre, &m.desc) || self.cx.lambdas.accesos.contains(&(c.nombre.0.clone(), m.nombre.clone(), m.desc.clone()));
        }
        if c.es_registro() && matches!((&*m.nombre, &*m.desc), ("toString", "()Ljava/lang/String;") | ("hashCode", "()I") | ("equals", "(Ljava/lang/Object;)Z")) {
            // Generados por el compilador con ObjectMethods.
            if let Ok(ir) = a_ir(m) {
                return ir.bloques.iter().flat_map(|b| &b.insts).any(|i| matches!(&i.op, Op::Din(d) if matches!(&d.arranque, Asa::Metodo(_, m) if m.clase.es_clase("java/lang/runtime/ObjectMethods"))));
            }
        }
        tarde
    }

    /// Índices de los parámetros sintéticos que no se escriben.
    fn sinteticos(&self, c: &Clase, m: &Metodo) -> Vec<usize> {
        let mut v = vec![];
        if &*m.nombre != "<init>" {
            return v;
        }
        if c.es_enum() {
            v.extend(0..2.min(m.tipo.args.len()));
        } else {
            if self.cx.param_externo(c, m) {
                v.push(0);
            }
            v.extend(self.cx.captura_ctor(c, m).into_iter().filter(|x| !es_this(&x.1)).map(|x| x.0 as usize));
        }
        v.sort_unstable();
        v.dedup();
        v
    }

    fn firma_completa(&self, m: &Metodo) -> Option<FirmaMetodo> {
        m.firma.as_ref().and_then(|s| firma_metodo(s)).and_then(|f| completar(f, &m.tipo))
    }

    /// Decompila y comprueba tipos.
    fn metodo(&self, c: &Clase, m: &Metodo, reservados: &HashSet<String>, capt: &Capturas) -> Cuerpo1 {
        if matches!(m.cuerpo, Cuerpo::Nada) {
            return Err(String::new());
        }
        self.total.fetch_add(1, Ordering::Relaxed);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.metodo0(c, m, reservados, capt)));
        r.unwrap_or_else(|_| Err("error interno del decompilador".into()))
    }

    fn metodo0(&self, c: &Clase, m: &Metodo, reservados: &HashSet<String>, capt: &Capturas) -> Cuerpo1 {
        let f = self.firma_completa(m);
        let (mut v, mut vars) = {
            // Los nombres de los parámetros conocidos se fijan antes de nombrar el resto.
            let nombres = self.nombres_param(c, m);
            let tipos: Vec<Tipo> = f.as_ref().map(|f| f.args.clone()).unwrap_or_else(|| m.tipo.args.clone());
            let (v, mut vars) = self.cx.metodo_con(c, m, reservados, &nombres)?;
            for x in &mut vars {
                if let Some(t) = x.param.and_then(|p| tipos.get(p as usize)) {
                    x.declarado = Some(t.clone());
                }
            }
            (v, vars)
        };
        if c.es_enum() && &*m.nombre == "<init>" {
            // super(nombre, ordinal) y el reenvío de ambos en this(…).
            for s in &mut v {
                if let S::Expr(E::Llamar(_, _, k, a)) = s {
                    if &*k.nombre == "<init>" {
                        if k.clase.nombre_clase() != Some(&c.nombre.0) {
                            *s = S::Nota(String::new());
                        } else if a.len() >= 2 {
                            a.drain(..2);
                            let mut n = (**k).clone();
                            n.tipo.args.drain(..2);
                            *k = std::sync::Arc::new(n);
                        }
                        break;
                    }
                }
            }
            v.retain(|s| *s != S::Nota(String::new()));
        }
        if &*m.nombre == "<clinit>" && c.es_enum() {
            self.constantes_enum(c, &mut v);
        }
        self.clases_locales(c, m, &mut v, &vars);
        if &*m.nombre == "<init>" {
            // Los campos finales constantes ya llevan su valor en la declaración.
            v.retain(|s| {
                !matches!(s, S::Expr(E::Asig(l, r)) if matches!(**r, E::Lit(_)) && matches!(&**l, E::Campo(Some(o), f) if **o == E::Este && c.campos.iter().any(|x| x.nombre == f.nombre && x.valor.is_some() && x.es(acc::FINAL))))
            });
        }
        let ret = f.as_ref().map(|f| f.ret.clone()).unwrap_or_else(|| m.tipo.ret.clone());
        let lanza = f.as_ref().filter(|f| !f.lanza.is_empty()).map(|f| f.lanza.clone()).unwrap_or_else(|| m.lanza.iter().map(|n| Tipo::clase(n)).collect());
        let params = f.map(|f| f.params).unwrap_or_default();
        let anonimas = self.anonimas(c, &v);
        let mut t = self.tipador(c, &mut vars, &params, ret);
        t.anonimas = anonimas;
        t.lanza = lanza;
        t.capt = Some(capt);
        t.auxiliar = Some(self.raiz.clone());
        t.cuerpo(&mut v);
        if t.relanza {
            self.relanza.store(true, Ordering::Relaxed);
        }
        if t.dudas > 0 {
            self.dudas.fetch_add(t.dudas, Ordering::Relaxed);
        }
        Ok((v, vars))
    }

    /// Clases anónimas creadas en `v`: se declaran con su supertipo si no se usa nada propio de ellas.
    fn anonimas(&self, c: &Clase, v: &[S]) -> HashMap<Nom, (Tipo, bool)> {
        let mut m = HashMap::new();
        let mut propias: HashSet<Nom> = HashSet::new();
        v.iter().for_each(|s| {
            s.todo_e(&mut |e| match e {
                E::Crear(k) => {
                    if let Some(k) = k.m.clase.nombre_clase().and_then(|n| self.cx.clases.get(n)) {
                        if k.nombre != c.nombre && k.encierra.is_some() && k.info_interna().is_none_or(|i| i.simple.is_none()) {
                            m.insert(k.nombre.0.clone(), (supertipo_anonima(k).0, false));
                        }
                    }
                }
                E::Campo(_, f) => {
                    propias.insert(f.clase.clone());
                }
                E::Llamar(_, _, k, _) if &*k.nombre != "<init>" => propias.extend(k.clase.nombre_clase().cloned()),
                _ => {}
            })
        });
        for (n, t) in &mut m {
            t.1 = propias.contains(n);
        }
        m
    }

    /// `A = new E("A", 0, args)` → creación sin nombre ni ordinal.
    fn constantes_enum(&self, c: &Clase, v: &mut [S]) {
        for s in v {
            let S::Expr(E::Asig(l, r)) = s else { continue };
            let E::Campo(None, f) = &**l else { continue };
            if f.clase != c.nombre.0 || !c.campos.iter().any(|x| x.nombre == f.nombre && x.es(acc::ENUM)) {
                continue;
            }
            let (m, a) = match &**r {
                E::Nuevo(m, a) => (m.clone(), a.clone()),
                E::Crear(k) if k.externo.is_none() && k.capt.is_empty() && k.args.len() == k.tipos.len() && k.tipos.len() >= 2 => {
                    let a = &k.args;
                    if matches!(a[0], E::Lit(Lit::Cadena(_))) && matches!(a[1], E::Lit(Lit::Int(_))) {
                        let (tipos, args) = (k.tipos[2..].to_vec(), a[2..].to_vec());
                        **r = E::Crear(Box::new(Crear { externo: None, m: k.m.clone(), args, tipos, capt: vec![], tcapt: vec![] }));
                    }
                    continue;
                }
                _ => continue,
            };
            // javac antiguo añade un parámetro sintético nulo al final para los cuerpos de constante.
            if a.len() < 2 || !matches!(a[0], E::Lit(Lit::Cadena(_))) || !matches!(a[1], E::Lit(Lit::Int(_))) {
                continue;
            }
            let tipos = m.tipo.args[2..].to_vec();
            **r = E::Crear(Box::new(Crear { externo: None, m, args: a[2..].to_vec(), tipos, capt: vec![], tcapt: vec![] }));
        }
    }

    /// Kotlin pasa los argumentos de una constante con cuerpo desde el constructor de ese cuerpo.
    fn args_constante(&self, c: &Clase, k: &Crear) -> Vec<E> {
        let Some(b) = k.m.clase.nombre_clase().filter(|n| **n != c.nombre.0).and_then(|n| self.cx.clases.get(n)) else { return vec![] };
        let Some(m) = b.metodo("<init>", &k.m.desc).filter(|_| b.superc.as_ref() == Some(&c.nombre.0)) else { return vec![] };
        let Ok((v, _)) = self.metodo(b, m, &HashSet::new(), &HashMap::new()) else { return vec![] };
        let super_ = v.into_iter().find_map(|s| match s {
            S::Expr(E::Llamar(_, _, k, a)) if &*k.nombre == "<init>" && a.len() > 2 => Some(a),
            _ => None,
        });
        let args = super_.map(|a| a[2..].to_vec()).unwrap_or_default();
        let mut usa = false;
        args.iter().for_each(|e| e.todo(&mut |e| usa |= matches!(e, E::Var(_) | E::Este)));
        if usa {
            self.cx.nota(format!("{}: los argumentos del constructor de una constante dependen de los del cuerpo y no se muestran", b.nombre.0));
            return vec![];
        }
        args
    }

    /// Nombre de cada parámetro si se conoce.
    fn nombres_param(&self, c: &Clase, m: &Metodo) -> Vec<Option<Nom>> {
        let n = m.tipo.args.len();
        let mut v = vec![None; n];
        if let (true, Some(cs)) = (c.es_registro() && &*m.nombre == "<init>", &c.componentes) {
            if cs.len() == n && cs.iter().zip(&m.tipo.args).all(|(c, t)| c.desc == *t) {
                return cs.iter().map(|c| Some(c.nombre.clone())).collect();
            }
        }
        if m.nombres_param.len() == n {
            for (x, (nom, _)) in v.iter_mut().zip(&m.nombres_param) {
                *x = nom.clone();
            }
        }
        v
    }

    /// Declara las clases locales del método justo antes de su primer uso.
    fn clases_locales(&self, c: &Clase, m: &Metodo, v: &mut Vec<S>, vars: &[Var]) {
        let mut ns: Vec<Nom> = vec![];
        for i in &c.internas {
            if i.externa.is_some() || i.simple.is_none() {
                continue;
            }
            let Some(k) = self.cx.clases.get(&i.nombre) else { continue };
            if let Some((e, Some((n, d)))) = &k.encierra {
                if *e == c.nombre.0 && *n == m.nombre && *d == m.desc {
                    ns.push(i.nombre.clone());
                }
            }
        }
        // En orden de posición: las últimas primero, para que cada una quede delante de quien la usa.
        for n in ns.iter().rev() {
            if !colocar_clase(v, n, vars) {
                let i = v.iter().position(|s| matches!(s, S::Clase(_))).unwrap_or(0);
                v.insert(i, S::Clase(n.clone()));
            }
        }
    }

    /// Reparte `<clinit>` (o el principio de un constructor) entre inicializadores de campo y bloques.
    #[allow(clippy::too_many_arguments)]
    fn repartir(&self, c: &Clase, v: Vec<S>, vars: &Rc<Vec<Var>>, est: bool, inits: &mut HashMap<usize, (E, Rc<Vec<Var>>)>, bloques: &mut Vec<(Option<usize>, bool, Vec<S>, Rc<Vec<Var>>)>, constantes: &mut Vec<(usize, E, Rc<Vec<Var>>)>) {
        let mut ultimo: Option<usize> = None;
        let mut resto: Vec<S> = vec![];
        // Variables que aún se usan a partir de cada sentencia.
        let mut despues: Vec<HashSet<u32>> = vec![HashSet::new()];
        for s in v.iter().rev() {
            let mut x = despues.last().cloned().unwrap_or_default();
            crate::azucar::aparecen(std::slice::from_ref(s), &mut x);
            despues.push(x);
        }
        despues.reverse();
        for (k, s) in v.into_iter().enumerate() {
            let mut campo = None;
            if let S::Expr(E::Asig(l, r)) = &s {
                let f = match &**l {
                    E::Campo(None, f) if est && f.clase == c.nombre.0 => Some(f),
                    E::Campo(Some(o), f) if !est && **o == E::Este && f.clase == c.nombre.0 => Some(f),
                    _ => None,
                };
                if let Some(i) = f.and_then(|f| c.campos.iter().position(|x| x.nombre == f.nombre && x.desc == f.tipo && x.es(acc::STATIC) == est)) {
                    let fc = &c.campos[i];
                    if est && fc.es(acc::SYNTHETIC) && !self.campo_visible(fc) {
                        continue;
                    }
                    if est && c.es_enum() && fc.es(acc::ENUM) {
                        constantes.push((i, (**r).clone(), vars.clone()));
                        continue;
                    }
                    // Solo si no depende de variables del bloque y respeta el orden.
                    if ultimo.is_none_or(|u| u < i) && fc.valor.is_none() && !inits.contains_key(&i) && !libres(r) && !resto.iter().any(|s| matches!(s, S::Decl(x, _) if despues[k].contains(x))) {
                        campo = Some((i, (**r).clone()));
                    }
                }
            }
            match campo {
                Some((i, e)) if !(!resto.is_empty() && c.es(acc::INTERFACE)) => {
                    if !resto.is_empty() {
                        bloques.push((ultimo, est, std::mem::take(&mut resto), vars.clone()));
                    }
                    inits.insert(i, (e, vars.clone()));
                    ultimo = Some(i);
                }
                _ => {
                    if matches!(s, S::Ret(None)) {
                        continue;
                    }
                    resto.push(s);
                }
            }
        }
        if !resto.is_empty() {
            if c.es(acc::INTERFACE) {
                self.cx.nota(format!("{}: la inicialización estática de la interfaz no cabe en sus campos", c.nombre.0));
            }
            bloques.push((ultimo, est, resto, vars.clone()));
        }
    }

    fn iniciales(&self, c: &Clase, hechos: &mut BTreeMap<usize, Cuerpo1>, anonima: bool, inits: &mut HashMap<usize, (E, Rc<Vec<Var>>)>, bloques: &mut Vec<(Option<usize>, bool, Vec<S>, Rc<Vec<Var>>)>) {
        let es_super = |s: &S, si: bool| matches!(s, S::Expr(E::Llamar(_, _, m, _)) if &*m.nombre == "<init>" && (m.clase.nombre_clase() != Some(&c.nombre.0)) == si);
        let ctores: Vec<usize> = hechos.keys().copied().filter(|i| &*c.metodos[*i].nombre == "<init>").collect();
        let mut con_super = vec![];
        for i in &ctores {
            match &hechos[i] {
                Ok((v, _)) => {
                    if v.iter().any(|s| es_super(s, false)) {
                        continue;
                    }
                    // En las enumeraciones no queda llamada a super.
                    let k = if c.es_enum() { Some(0) } else { v.iter().position(|s| es_super(s, true)).map(|k| k + 1) };
                    match k {
                        Some(k) => con_super.push((*i, k)),
                        None => return,
                    }
                }
                Err(_) => return,
            }
        }
        let Some(&(primero, ini)) = con_super.first() else { return };
        if anonima {
            let Some(Ok((v, vars))) = hechos.remove(&primero) else { return };
            let v: Vec<S> = v.into_iter().skip(ini).collect();
            self.repartir(c, v, &Rc::new(vars), false, inits, bloques, &mut vec![]);
            return;
        }
        let Ok((v0, vars0)) = &hechos[&primero] else { return };
        let mut n = 0;
        let mut ultimo = None;
        for (j, s) in v0[ini..].iter().enumerate() {
            let S::Expr(E::Asig(l, r)) = s else { break };
            let E::Campo(Some(o), f) = &**l else { break };
            if **o != E::Este || f.clase != c.nombre.0 || libres(r) || con_parametros(r, vars0) {
                break;
            }
            let Some(i) = c.campos.iter().position(|x| x.nombre == f.nombre && x.desc == f.tipo && !x.es(acc::STATIC)) else { break };
            if ultimo.is_some_and(|u| u >= i) || c.campos[i].valor.is_some() || c.campos[i].es(acc::SYNTHETIC) {
                break;
            }
            let t = normal(s);
            let iguales = con_super[1..].iter().all(|(k, ini)| matches!(&hechos[k], Ok((v, _)) if v.get(ini + j).is_some_and(|x| normal(x) == t)));
            if !iguales {
                break;
            }
            ultimo = Some(i);
            n = j + 1;
        }
        if n == 0 {
            return;
        }
        let vars = Rc::new(vars0.clone());
        for (k, (i, ini)) in con_super.iter().enumerate() {
            if let Some(Ok((v, _))) = hechos.get_mut(i) {
                let q: Vec<S> = v.drain(*ini..ini + n).collect();
                if k == 0 {
                    self.repartir(c, q, &vars, false, inits, bloques, &mut vec![]);
                }
            }
        }
    }

    /// Miembros que el lenguaje ya aporta: constructor por defecto, canónico y accesores de registro.
    fn metodo_implicito(&self, c: &Clase, m: &Metodo, r: &Cuerpo1) -> bool {
        let Ok((v, _)) = r else { return false };
        let anonima = c.encierra.is_some() && c.info_interna().is_none_or(|i| i.simple.is_none());
        let sin_ret: Vec<&S> = v.iter().filter(|s| **s != S::Ret(None)).collect();
        if &*m.nombre == "<init>" {
            if anonima {
                return true;
            }
            if let (true, Some(cs)) = (c.es_registro(), &c.componentes) {
                if cs.len() != m.tipo.args.len() || !cs.iter().zip(&m.tipo.args).all(|(c, t)| c.desc == *t) || !m.anots.is_empty() {
                    return false;
                }
                let resto: Vec<&&S> = sin_ret.iter().filter(|s| !matches!(s, S::Expr(E::Llamar(_, _, m, _)) if &*m.nombre == "<init>")).collect();
                let Ok((_, vars)) = r else { return false };
                return resto.len() == cs.len()
                    && resto.iter().zip(cs.iter().enumerate()).all(|(s, (i, k))| matches!(s, S::Expr(E::Asig(l, r)) if matches!(&**l, E::Campo(Some(o), f) if **o == E::Este && f.nombre == k.nombre) && matches!(**r, E::Var(v) if vars[v as usize].param == Some(i as u32))));
            }
            let n_ctor = c.metodos.iter().filter(|x| &*x.nombre == "<init>" && !x.es(acc::SYNTHETIC)).count();
            let vacio = sin_ret.is_empty() || sin_ret.len() == 1 && matches!(sin_ret[0], S::Expr(E::Llamar(_, Some(o), k, a)) if &*k.nombre == "<init>" && a.is_empty() && **o == E::Este && k.clase.nombre_clase() != Some(&c.nombre.0));
            let acceso = c.info_interna().map(|i| i.acceso).unwrap_or(c.acceso) & 7;
            return n_ctor == 1 && vacio && self.sinteticos(c, m).len() == m.tipo.args.len() && (m.acceso & 7 == acceso || c.es_enum() || c.encierra.is_some() && m.acceso & 7 == 0) && m.anots.is_empty() && m.lanza.is_empty();
        }
        if let (true, Some(cs), true) = (c.es_registro(), &c.componentes, m.tipo.args.is_empty()) {
            return cs.iter().any(|k| k.nombre == m.nombre && k.desc == m.tipo.ret)
                && matches!(&sin_ret[..], [S::Ret(Some(E::Campo(Some(o), f)))] if **o == E::Este && f.nombre == m.nombre && f.clase == c.nombre.0);
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn escribir_metodo(&self, c: &Clase, m: &Metodo, r: Cuerpo1, capt: &Capturas, fuera: &HashSet<String>, ind: usize, prof: u32, o: &mut String) {
        self.de_kotlin(&m.kotlin, o, ind);
        self.anotaciones(&m.anots, o, ind);
        let interfaz = c.es(acc::INTERFACE);
        for (b, s) in [
            (acc::PUBLIC, "public "),
            (acc::PROTECTED, "protected "),
            (acc::PRIVATE, "private "),
            (acc::ABSTRACT, "abstract "),
            (acc::STATIC, "static "),
            (acc::FINAL, "final "),
            (acc::SYNCHRONIZED, "synchronized "),
            (acc::NATIVE, "native "),
        ] {
            if m.es(b) && !(interfaz && matches!(b, acc::PUBLIC | acc::ABSTRACT)) && !(c.es_enum() && &*m.nombre == "<init>") {
                o.push_str(s);
            }
        }
        if m.es(acc::STRICT) && c.version < 60 && !m.es(acc::ABSTRACT) && c.version >= 46 {
            o.push_str("strictfp ");
        }
        let sin_cuerpo = m.es(acc::ABSTRACT | acc::NATIVE);
        if interfaz && !m.es(acc::ABSTRACT | acc::STATIC | acc::PRIVATE) {
            o.push_str("default ");
        }
        let f = self.firma_completa(m);
        if let Some(f) = f.as_ref().filter(|f| !f.params.is_empty()) {
            let k = o.len();
            params_tipo(&f.params, o);
            if o.len() > k {
                o.push(' ');
            }
        }
        if &*m.nombre == "<init>" {
            o.push_str(&self.simple(&c.nombre));
        } else {
            tipo(f.as_ref().map(|f| &f.ret).unwrap_or(&m.tipo.ret), o);
            o.push(' ');
            o.push_str(&ident(&m.nombre));
        }
        o.push('(');
        let quitar = self.sinteticos(c, m);
        let quedan: Vec<usize> = (0..m.tipo.args.len()).filter(|i| !quitar.contains(i)).collect();
        let nombres = self.nombres_param(c, m);
        let mut usados: HashSet<String> = HashSet::new();
        for (j, &i) in quedan.iter().enumerate() {
            if j > 0 {
                o.push_str(", ");
            }
            let an = if m.anots_param.len() == quedan.len() { m.anots_param.get(j) } else { m.anots_param.get(i) };
            for a in an.into_iter().flatten() {
                self.anotacion(a, o);
                o.push(' ');
            }
            let t = f.as_ref().and_then(|f| f.args.get(i)).unwrap_or(&m.tipo.args[i]);
            tipo_param(t, m.es(acc::VARARGS) && j + 1 == quedan.len(), o);
            o.push(' ');
            let n = match &r {
                Ok((_, vars)) => vars.iter().find(|v| v.param == Some(i as u32)).and_then(|v| v.nombre.clone()).map(|s| s.to_string()),
                Err(_) => None,
            };
            let mut n = n.unwrap_or_else(|| nombres[i].as_ref().map(|s| ident(s)).unwrap_or_else(|| format!("p{i}")));
            while !usados.insert(n.clone()) {
                n.push('_');
            }
            o.push_str(&n);
        }
        o.push(')');
        let ls: Vec<Tipo> = match &f {
            Some(f) if f.lanza.len() == m.lanza.len() => f.lanza.clone(),
            _ => m.lanza.iter().map(|n| Tipo::clase(n)).collect(),
        };
        for (i, t) in ls.iter().enumerate() {
            o.push_str(if i == 0 { " throws " } else { ", " });
            tipo(t, o);
        }
        if let Some(d) = &m.defecto {
            o.push_str(" default ");
            self.valor(d, o);
        }
        if sin_cuerpo {
            o.push(';');
            return;
        }
        o.push(' ');
        match r {
            Ok((mut v, vars)) => {
                if v.last() == Some(&S::Ret(None)) {
                    v.pop();
                }
                if matches!(v.first(), Some(S::Expr(E::Llamar(_, Some(o), k, a))) if &*k.nombre == "<init>" && a.is_empty() && **o == E::Este && k.clase.nombre_clase() != Some(&c.nombre.0)) {
                    v.remove(0);
                }
                let mut capt = capt.clone();
                self.capturas_locales(&v, c, &vars, &mut capt, fuera, prof);
                let mut p = Em::nuevo(self, c, &vars, &capt, fuera, ind, prof);
                p.bloque(&v);
                o.push_str(&p.o);
            }
            Err(e) => {
                if matches!(m.cuerpo, Cuerpo::Nada) {
                    o.push_str("{ /* sin código en el archivo */ }");
                    return;
                }
                self.fallo(c, m, &e);
                o.push('{');
                sangria(o, ind + 1);
                o.push_str(&format!("// Leviathan no pudo recuperar este método: {}", e.replace('\\', "/").replace('\n', " ")));
                for l in self.desensamblado(m) {
                    sangria(o, ind + 1);
                    o.push_str("// ");
                    o.push_str(&l);
                }
                sangria(o, ind + 1);
                o.push_str("throw new \u{1}java/lang/UnsupportedOperationException\u{2}(\"método no recuperado\");");
                sangria(o, ind);
                o.push('}');
            }
        }
    }

    /// Nombres con que se ven las variables capturadas por las clases locales del método.
    fn capturas_locales(&self, v: &[S], c: &Clase, vars: &[Var], capt: &mut Capturas, fuera: &HashSet<String>, prof: u32) {
        let mut nuevas = vec![];
        let base = capt.clone();
        let mut em = Em::nuevo(self, c, vars, &base, fuera, 0, prof);
        v.iter().for_each(|s| {
            s.todo_e(&mut |e| {
                if let E::Crear(k) = e {
                    if let Some(n) = k.m.clase.nombre_clase() {
                        for (f, e) in &k.capt {
                            // Una creación desde la propia clase pasa su mismo campo.
                            if !matches!(e, E::Campo(..)) {
                                nuevas.push(((n.clone(), f.clone()), (em.texto_capt(e), em.tipo_capt(e))));
                            }
                        }
                    }
                }
            })
        });
        capt.extend(nuevas);
    }

    // ---------------------------------------------------------------- anotaciones

    /// Declaración original, como comentario.
    fn de_kotlin(&self, d: &Option<Nom>, o: &mut String, ind: usize) {
        if let Some(d) = d {
            o.push_str("// Kotlin: ");
            o.push_str(d);
            sangria(o, ind);
        }
    }

    fn anotaciones(&self, v: &[Anot], o: &mut String, ind: usize) {
        for a in v {
            if a.tipo.es_clase("kotlin/Metadata") {
                continue;
            }
            self.anotacion(a, o);
            sangria(o, ind);
        }
    }

    fn anotacion(&self, a: &Anot, o: &mut String) {
        o.push('@');
        tipo(&a.tipo, o);
        if let [(n, v)] = &a.valores[..] {
            if &**n == "value" {
                o.push('(');
                self.valor(v, o);
                o.push(')');
                return;
            }
        }
        for (i, (n, v)) in a.valores.iter().enumerate() {
            o.push_str(if i == 0 { "(" } else { ", " });
            o.push_str(&ident(n));
            o.push_str(" = ");
            self.valor(v, o);
        }
        if !a.valores.is_empty() {
            o.push(')');
        }
    }

    fn valor(&self, v: &ValorAnot, o: &mut String) {
        match v {
            ValorAnot::Lit(l, t) => o.push_str(&constante(l, t)),
            ValorAnot::Enum(t, n) => {
                tipo(t, o);
                o.push('.');
                o.push_str(&ident(n));
            }
            ValorAnot::Anot(a) => self.anotacion(a, o),
            ValorAnot::Lista(v) => {
                if let [x] = &v[..] {
                    return self.valor(x, o);
                }
                o.push('{');
                for (i, x) in v.iter().enumerate() {
                    if i > 0 {
                        o.push_str(", ");
                    }
                    self.valor(x, o);
                }
                o.push('}');
            }
        }
    }
}

/// Literal con el tipo del campo o del elemento de anotación.
fn constante(l: &Lit, t: &Tipo) -> String {
    match (l, t) {
        (Lit::Int(v), Tipo::Bool) => (*v != 0).to_string(),
        (Lit::Int(v), Tipo::Char) => literal(&Lit::Char(*v as u16)),
        // Los infinitos y NaN se escriben sin depender de la propia clase que los define.
        (Lit::Int(v), _) => v.to_string(),
        (Lit::Long(v), _) => format!("{v}L"),
        (Lit::Double(b), _) if !f64::from_bits(*b).is_finite() => if f64::from_bits(*b).is_nan() { "0.0 / 0.0" } else if f64::from_bits(*b) > 0.0 { "1.0 / 0.0" } else { "-1.0 / 0.0" }.into(),
        (Lit::Float(b), _) if !f32::from_bits(*b).is_finite() => if f32::from_bits(*b).is_nan() { "0.0f / 0.0f" } else if f32::from_bits(*b) > 0.0 { "1.0f / 0.0f" } else { "-1.0f / 0.0f" }.into(),
        (l, _) => literal(l),
    }
}

fn params_tipo(v: &[ParamTipo], o: &mut String) {
    if v.is_empty() {
        return;
    }
    o.push('<');
    for (i, p) in v.iter().enumerate() {
        if i > 0 {
            o.push_str(", ");
        }
        o.push_str(&ident(&p.nombre));
        let ls: Vec<&Tipo> = p.limites.iter().collect();
        if ls.len() == 1 && ls[0].es_objeto() {
            continue;
        }
        for (j, l) in ls.iter().enumerate() {
            o.push_str(if j == 0 { " extends " } else { " & " });
            tipo(l, o);
        }
    }
    o.push('>');
}

fn tipo_param(t: &Tipo, varargs: bool, o: &mut String) {
    match t {
        Tipo::Arreglo(e) if varargs => {
            tipo(e, o);
            o.push_str("...");
        }
        t => tipo(t, o),
    }
}

/// ¿Lee variables que no declara ella misma (fuera de sus lambdas)?
fn libres(e: &E) -> bool {
    let mut usadas = HashSet::new();
    let mut propias = HashSet::new();
    e.todo(&mut |x| match x {
        E::Var(v) => {
            usadas.insert(*v);
        }
        E::Lambda(l) => {
            propias.extend(l.params.iter().copied());
            l.cuerpo.iter().flatten().for_each(|s| declaradas(s, &mut propias));
        }
        E::Es(_, p) => crate::azucar::patron_vars(p, &mut |v| {
            propias.insert(v);
        }),
        E::Switch(s) => s.casos.iter().for_each(|c| {
            for e in &c.etiquetas {
                if let Etiqueta::Patron(p, _) = e {
                    crate::azucar::patron_vars(p, &mut |v| {
                        propias.insert(v);
                    });
                }
            }
            c.cuerpo.iter().for_each(|s| declaradas(s, &mut propias));
        }),
        _ => {}
    });
    !usadas.is_subset(&propias)
}

fn declaradas(s: &S, o: &mut HashSet<u32>) {
    s.todo_s(&mut |s| match s {
        S::Decl(x, _) | S::ParaCada(_, x, _, _) => {
            o.insert(*x);
        }
        S::Try(r, _, k, _) => {
            o.extend(r.iter().map(|r| r.var));
            o.extend(k.iter().filter_map(|k| k.var));
        }
        S::Switch(_, _, cs) => {
            for e in cs.iter().flat_map(|c| &c.etiquetas) {
                if let Etiqueta::Patron(p, _) = e {
                    crate::azucar::patron_vars(p, &mut |v| {
                        o.insert(v);
                    });
                }
            }
        }
        _ => {}
    });
}

fn con_parametros(e: &E, vars: &[Var]) -> bool {
    let mut r = false;
    e.todo(&mut |x| r |= matches!(x, E::Var(v) if vars.get(*v as usize).is_some_and(|v| v.param.is_some_and(|p| p != u32::MAX))));
    r
}

/// Forma comparable de una sentencia, independiente de la numeración de variables.
fn normal(s: &S) -> String {
    let mut s = s.clone();
    let mut m: HashMap<u32, u32> = HashMap::new();
    s.todo_e_mut(&mut |e| {
        let mut n = |x: &mut u32| {
            let k = m.len() as u32;
            *x = *m.entry(*x).or_insert(k);
        };
        match e {
            E::Var(x) => n(x),
            E::Lambda(l) => l.params.iter_mut().for_each(n),
            _ => {}
        }
    });
    let t = format!("{s:?}");
    // Las declaraciones interiores conservan su número: solo importa la forma.
    if t.contains("Decl(") { format!("{t}#") } else { t }
}

fn menciona(t: &Tipo, n: &Nom) -> bool {
    match t {
        Tipo::Clase(c) => c.nombre == *n || c.args.iter().any(|a| menciona(a, n)),
        Tipo::Arreglo(e) | Tipo::Extiende(e) | Tipo::Super(e) => menciona(e, n),
        _ => false,
    }
}

fn e_menciona(e: &E, n: &Nom) -> bool {
    match e {
        E::Crear(c) => menciona(&c.m.clase, n),
        E::Nuevo(m, _) | E::Llamar(_, _, m, _) => menciona(&m.clase, n) || m.tipo.args.iter().chain([&m.tipo.ret]).any(|t| menciona(t, n)),
        E::Campo(_, f) => f.clase == *n || menciona(&f.tipo, n),
        E::NuevoArr(t, _) | E::ArrLit(t, _, _) | E::Cast(t, _) | E::Lit(Lit::Clase(t)) => menciona(t, n),
        E::Es(_, Patron::Tipo(t) | Patron::Var(t, _)) => menciona(t, n),
        E::Lambda(l) => l.inst.args.iter().chain([&l.inst.ret]).any(|t| menciona(t, n)) || matches!(&l.impl_, Asa::Metodo(_, m) if menciona(&m.clase, n)),
        _ => false,
    }
}

/// Inserta `S::Clase(n)` en el bloque más interior que contiene todos sus usos.
fn colocar_clase(v: &mut Vec<S>, n: &Nom, vars: &[Var]) -> bool {
    let declara = |s: &S| match s {
        S::Decl(x, _) | S::ParaCada(_, x, _, _) => vars.get(*x as usize).is_some_and(|v| menciona(&v.tipo, n) || v.declarado.as_ref().is_some_and(|t| menciona(t, n))),
        _ => false,
    };
    let usa = |s: &S| {
        let mut r = false;
        s.todo_e(&mut |e| r |= e_menciona(e, n));
        s.todo_s(&mut |s| r |= declara(s));
        r
    };
    let con: Vec<usize> = (0..v.len()).filter(|i| usa(&v[*i])).collect();
    let Some(&i) = con.first() else { return false };
    if con.len() == 1 {
        let mut directa = declara(&v[i]);
        v[i].exprs(&mut |e| e.todo(&mut |e| directa |= e_menciona(e, n)));
        if !directa {
            let mut k = 0;
            v[i].bloques(&mut |b| k += b.iter().any(&usa) as u32);
            if k == 1 {
                let mut hecho = false;
                v[i].bloques_mut(&mut |b| hecho = hecho || colocar_clase(b, n, vars));
                if hecho {
                    return true;
                }
            }
        }
    }
    v.insert(i, S::Clase(n.clone()));
    true
}

/// Resuelve las marcas de clase: importa lo que puede nombrarse sin ambigüedad y califica el resto.
pub fn resolver(u: &Unidad, texto: &str) -> (Vec<String>, String) {
    let raiz = &u.raiz;
    let paquete = raiz.rfind('/').map(|i| &raiz[..i]).unwrap_or("");
    let mut refs: BTreeSet<&str> = BTreeSet::new();
    let mut r = texto;
    while let Some(i) = r.find('\u{1}') {
        let Some(j) = r[i..].find('\u{2}') else { break };
        refs.insert(&r[i + 1..i + j]);
        r = &r[i + j + 1..];
    }
    // Camino desde la clase superior: [superior, A, B].
    let camino = |n: &str| -> (String, Vec<String>) {
        let mut v = vec![];
        let mut n = n.to_string();
        for _ in 0..40 {
            if let Some(c) = u.cx.clases.get(&*n) {
                if c.encierra.is_some() {
                    // Clase local: solo su nombre simple.
                    v.push(c.info_interna().and_then(|i| i.simple.clone()).map(|s| ident(&s)).unwrap_or_else(|| ident(n.rsplit('/').next().unwrap_or(&n))));
                    v.reverse();
                    return (String::new(), v);
                }
            }
            let e = u.anidadas.get(&*n).cloned().or_else(|| u.cx.mundo.clase(&n).and_then(|c| c.externa.clone()));
            match e {
                Some((e, s)) if *e != *n => {
                    v.push(ident(&s));
                    n = e.to_string();
                }
                _ => break,
            }
        }
        v.reverse();
        (n, v)
    };
    // Nombres simples ocupados: las clases del archivo y las miembro heredadas.
    let mut ocupados: HashMap<String, String> = HashMap::new();
    let mut ambiguos: HashSet<String> = HashSet::new();
    let mut dentro: Vec<Nom> = vec![raiz.clone()];
    let mut i = 0;
    while i < dentro.len() && i < 5000 {
        let n = dentro[i].clone();
        i += 1;
        if let Some(c) = u.cx.clases.get(&n) {
            for k in &c.internas {
                if k.externa.as_ref() == Some(&n) && k.simple.is_some() && !dentro.contains(&k.nombre) {
                    dentro.push(k.nombre.clone());
                }
            }
            for k in c.internas.iter().filter(|k| k.externa.is_none()) {
                if let Some(s) = &k.simple {
                    if u.cx.clases.get(&k.nombre).is_some_and(|x| x.encierra.as_ref().is_some_and(|e| e.0 == n)) {
                        ambiguos.insert(ident(s));
                        if !dentro.contains(&k.nombre) {
                            dentro.push(k.nombre.clone());
                        }
                    }
                }
            }
            for s in c.internas.iter().filter(|k| k.externa.is_none() && k.simple.is_none()) {
                if u.cx.clases.get(&s.nombre).is_some_and(|x| x.encierra.as_ref().is_some_and(|e| e.0 == n)) && !dentro.contains(&s.nombre) {
                    dentro.push(s.nombre.clone());
                }
            }
        }
        for (s, b) in u.cx.mundo.miembros_heredados(&n) {
            let s = ident(&s);
            match ocupados.get(&s) {
                Some(x) if **x != *b => {
                    ambiguos.insert(s);
                }
                Some(_) => {}
                None => {
                    ocupados.insert(s, b.to_string());
                }
            }
        }
        // Las variables de tipo y los campos también tapan nombres.
        if let Some(c) = u.cx.clases.get(&n) {
            ambiguos.extend(c.campos.iter().filter(|f| !f.es(acc::SYNTHETIC)).map(|f| ident(&f.nombre)));
            let f = c.firma.as_ref().and_then(|s| firma_clase(s)).unwrap_or_default();
            let ms = c.metodos.iter().filter_map(|m| m.firma.as_ref().and_then(|s| firma_metodo(s))).flat_map(|f| f.params);
            ambiguos.extend(f.params.into_iter().chain(ms).map(|p| ident(&p.nombre)));
        }
    }
    let simple_raiz = ident(raiz.rsplit('/').next().unwrap_or(raiz));
    ocupados.insert(simple_raiz.clone(), raiz.to_string());
    let mut imports: BTreeMap<String, String> = BTreeMap::new();
    let mut nombre: HashMap<&str, String> = HashMap::new();
    let mut propias: HashSet<&str> = HashSet::new();
    for n in refs {
        let (sup, resto) = camino(n);
        if sup.is_empty() {
            nombre.insert(n, resto.join("."));
            continue;
        }
        // Clase del propio archivo por su nombre simple.
        if sup == **raiz {
            propias.insert(n);
            continue;
        }
        let (paq, s) = sup.rsplit_once('/').unwrap_or(("", &sup));
        let s = ident(s);
        let calificado = if paq.is_empty() { s.clone() } else { format!("{}.{s}", paq.split('/').map(ident).collect::<Vec<_>>().join(".")) };
        let libre = !ambiguos.contains(&s) && ocupados.get(&s).is_none_or(|b| *b == sup) && imports.get(&s).is_none_or(|q| *q == calificado);
        let base = if paq == paquete {
            if libre { s.clone() } else { calificado }
        } else if libre && !paq.is_empty() {
            // Una clase del mismo paquete con ese nombre se taparía al importar.
            let hermana = if paquete.is_empty() { s.clone() } else { format!("{paquete}/{s}") };
            if u.cx.mundo.existe(&hermana) && paq != "java/lang" && texto.contains(&format!("\u{1}{hermana}\u{2}")) {
                calificado
            } else if paq == "java/lang" && !u.cx.mundo.existe(&hermana) {
                s.clone()
            } else if texto.contains(&format!("\u{1}{hermana}\u{2}")) {
                calificado
            } else {
                imports.insert(s.clone(), calificado);
                s.clone()
            }
        } else {
            calificado
        };
        nombre.insert(n, std::iter::once(base).chain(resto).collect::<Vec<_>>().join("."));
    }
    // Las clases del propio archivo se nombran según desde dónde se ven.
    let mut miembros: HashMap<&str, HashMap<String, Nom>> = HashMap::new();
    let mut pila: Vec<&str> = vec![];
    let mut o = String::with_capacity(texto.len());
    let mut r = texto;
    while let Some(i) = r.find(['\u{1}', '\u{3}', '\u{5}']) {
        o.push_str(&r[..i]);
        if r[i..].starts_with('\u{5}') {
            pila.pop();
            r = &r[i + 1..];
            continue;
        }
        let Some(j) = r[i..].find(['\u{2}', '\u{4}']) else { break };
        let n = &r[i + 1..i + j];
        if r[i..].starts_with('\u{3}') {
            pila.push(n);
            miembros.entry(n).or_insert_with(|| {
                let mut m = HashMap::new();
                // Las variables de tipo tapan a las clases; las propias, a las heredadas.
                if let Some(c) = u.cx.clases.get(n) {
                    let f = c.firma.as_ref().and_then(|s| firma_clase(s)).unwrap_or_default();
                    f.params.into_iter().for_each(|p| {
                        m.insert(ident(&p.nombre), "".into());
                    });
                    if let Some(s) = c.info_interna().and_then(|i| i.simple.clone()) {
                        m.entry(ident(&s)).or_insert_with(|| c.nombre.0.clone());
                    }
                }
                let propias: Vec<String> = u.cx.mundo.clase(n).map(|c| c.miembros.iter().map(|x| ident(&x.0)).collect()).unwrap_or_default();
                let mut her: HashMap<String, Nom> = HashMap::new();
                for (s, b) in u.cx.mundo.miembros_heredados(n) {
                    let s = ident(&s);
                    // Dos heredadas con el mismo nombre: ambiguo.
                    if !propias.contains(&s) && her.get(&s).is_some_and(|x| *x != b) {
                        her.insert(s, "".into());
                    } else {
                        her.entry(s).or_insert(b);
                    }
                }
                her.into_iter().for_each(|(s, b)| {
                    m.entry(s).or_insert(b);
                });
                m
            });
        } else if propias.contains(n) {
            // Cadena raíz → … → n.
            let mut cadena: Vec<(Nom, String)> = vec![];
            let mut x: Nom = n.into();
            while x != *raiz && cadena.len() < 40 {
                let s = u.simple(&x);
                let e = u.anidadas.get(&x).map(|e| e.0.clone()).unwrap_or_else(|| raiz.clone());
                cadena.push((x, s));
                x = e;
            }
            cadena.push((raiz.clone(), simple_raiz.clone()));
            let visible = |s: &str, b: &str| pila.iter().rev().find_map(|k| miembros.get(k).and_then(|m| m.get(s))).map(|x| **x == *b).unwrap_or(*b == **raiz);
            let k = cadena.iter().position(|(b, s)| visible(s, b)).unwrap_or(cadena.len() - 1);
            let v: Vec<&str> = cadena[..=k].iter().rev().map(|c| c.1.as_str()).collect();
            o.push_str(&v.join("."));
        } else {
            o.push_str(nombre.get(n).map(|s| s.as_str()).unwrap_or("Object"));
        }
        r = &r[i + j + 1..];
    }
    o.push_str(r);
    (imports.into_values().collect(), o)
}
