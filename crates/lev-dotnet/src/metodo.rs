//! Recorrido completo de un método: IL → intermedia → SSA → reducción → estructura → azúcar → texto.

use crate::ajuste::Ajuste;
use crate::declarar::{declarar, declarar_en_lambdas, nombrar};
use crate::emision::Emi;
use crate::estructura::estructurar;
use crate::importar::{Ctx, importar};
use crate::ir::*;
use crate::meta::t;
use crate::modulo::Modulo;
use crate::nombres::{Arch, Nombres, Tipador};
use crate::reducir::Reductor;
use crate::tipos::*;
use crate::{azucar, il, ssa};
use std::collections::HashSet;

/// Cuerpo ya escrito, sin sangría inicial.
#[derive(Default, Clone, Debug)]
pub struct Hecho {
    pub texto: String,
    /// Asignaciones a campos previas a la llamada al constructor base: (campo, valor).
    pub inis: Vec<(u32, String)>,
    /// Alguna inicialización usa parámetros del constructor.
    pub inis_con_params: bool,
    /// Esos inicializadores pueden correr tras el constructor base sin que se note.
    pub movible: bool,
    pub opacas: usize,
    pub colas: usize,
    pub cadena: Option<String>,
    pub cadena_this: bool,
    pub vacio: bool,
    /// La base es `object`: los inicializadores pueden ir en el cuerpo sin que se note.
    pub sin_base: bool,
    pub asinc: bool,
    pub inseguro: bool,
    /// Contiene `await`: lo no seguro va en bloques.
    pub espera: bool,
    pub bloque_inseguro: bool,
    pub notas: Vec<String>,
    pub gotos: usize,
    /// Miembros generados por el compilador que el texto menciona: (tabla, fila).
    pub refs: Vec<(usize, u32)>,
}

pub struct Global<'x, 'a> {
    pub m: &'x Modulo<'a>,
    pub n: &'x Nombres,
    pub depuracion: bool,
    /// Argumentos de dependencias desconocidas que en algún método se han visto `out`.
    pub fuera: std::sync::Mutex<HashSet<String>>,
    /// Propiedades `init` que hay que declarar `set`.
    pub init_sueltos: std::sync::Mutex<HashSet<u32>>,
    /// Campos `readonly` asignados fuera de un constructor: (propiedad cuyo `init` lo hace o 0, campo).
    pub lectura_rota: std::sync::Mutex<HashSet<(u32, u32)>>,
}

pub fn cuerpo_il(m: &Modulo, fila: u32) -> Result<il::Cuerpo, String> {
    if m.sin_il(fila) {
        return Err(crate::formas::SIN_IL.into());
    }
    let rva = m.meta.celda(t::METHOD, fila, 0);
    il::leer(&m.pe, rva)
}

/// Fases comunes hasta el árbol de sentencias, sin ajustar tipos: (función, cuerpo, asíncrono, iterador).
pub fn cuerpo_arbol(g: &Global, c: &Ctx, fila: u32) -> Result<(Func, Vec<Sent>, bool, bool), String> {
    cuerpo_arbol_(g, c, fila, false)
}

fn cuerpo_arbol_(g: &Global, c: &Ctx, fila: u32, plano: bool) -> Result<(Func, Vec<Sent>, bool, bool), String> {
    let mut nota = None;
    match crate::maquinas::reconstruir(g, c, fila) {
        Some(Ok(x)) => return Ok(x),
        Some(Err(e)) => nota = Some(format!("máquina de estados sin reconstruir ({e}): se muestra su forma compilada")),
        None => {}
    }
    let cuerpo = cuerpo_il(g.m, fila)?;
    let mut f = importar(c, fila, &cuerpo)?;
    f.notas.extend(nota);
    f.opacas = f.desenredar();
    f.cada_expr_mut(&mut |e| e.recorrer_mut(&mut |x| crate::iniciales::sobre_datos(g.m, x)));
    f.propagar_fijos();
    if g.m.meta.texto(t::METHOD, fila, 3) != ".ctor" {
        f.copiar_this(g.m);
    }
    crate::estructura::reentradas(&mut f);
    crate::maquinas::duplicar_retornos(&mut f);
    preparar(g, &mut f, g.m.meta.texto(t::METHOD, fila, 3) == ".ctor")?;
    f.plano = plano;
    let v = estructurar(&mut f)?;
    Ok((f, v, false, false))
}

/// Expresión que ni falla ni depende de cuándo se evalúe.
fn pura(e: &Expr) -> bool {
    match &e.k {
        K::Var(_) | K::Int(_) | K::R4(_) | K::R8(_) | K::Cad(_) | K::Nulo | K::Defecto => true,
        K::Conv(x, false, _) => pura(x),
        _ => false,
    }
}

/// ¿El constructor (y los de sus bases) solo usa `this` para sus propios campos? Entonces nadie puede ver si los de la
/// clase derivada ya tenían valor. Con `inerte`, además no hace nada que se note fuera del propio objeto.
fn sin_fuga(m: &Modulo, r: &crate::modulo::RefMetodo, prof: u32, inerte: bool) -> bool {
    if r.decl == Tipo::Objeto {
        return true;
    }
    if r.def == 0 || prof > 20 || m.metodos_de(m.duenio_metodo[r.def as usize]).any(|f| m.meta.texto(t::METHOD, f, 3) == "Finalize") {
        return false;
    }
    let c = Ctx { m, targs: vec![], margs: vec![] };
    let Ok(mut f) = cuerpo_il(m, r.def).and_then(|x| importar(&c, r.def, &x)) else { return false };
    f.desenredar();
    fn mira(m: &Modulo, e: &Expr, prof: u32, inerte: bool) -> bool {
        match &e.k {
            K::Var(0) | K::DirVar(0) => false,
            K::Campo(Some(o), _) if matches!(o.k, K::Var(0)) => true,
            K::Llamar { m: b, args, .. } if &*b.nombre == ".ctor" && args.first().is_some_and(|a| matches!(a.k, K::Var(0))) => args[1..].iter().all(|a| mira(m, a, prof, inerte)) && sin_fuga(m, b, prof + 1, inerte),
            K::Nuevo(b, _) if inerte && !(b.def == 0 && b.params.is_empty() && matches!(b.decl.nom(), Some(n) if n.ns.starts_with("System.Collections"))) => false,
            K::Asig(l, _) if inerte && !matches!(&l.k, K::Var(_)) && !matches!(&l.k, K::Campo(Some(o), _) if matches!(o.k, K::Var(0))) => false,
            K::Llamar { .. } | K::LlamarPtr(..) | K::Prop { .. } | K::LanzarE(_) | K::Bin(..) | K::Cast(_) | K::Elem(..) | K::Deref(_) | K::NuevaMat(_) | K::Campo(..) if inerte => false,
            K::Lambda(_) => false,
            _ => {
                let mut bien = true;
                e.cada_hijo(&mut |h| bien = bien && mira(m, h, prof, inerte));
                bien
            }
        }
    }
    let mut bien = true;
    f.cada_expr(&mut |e| bien = bien && mira(m, e, prof, inerte));
    bien && (!inerte || f.bloques.iter().filter(|b| b.vivo).all(|b| matches!(b.term, Term::Ir(_) | Term::Ret(None))))
}

pub fn preparar(g: &Global, f: &mut Func, ctor: bool) -> Result<(), String> {
    ssa::separar(g.m, f);
    let mut r = Reductor::nuevo(g.m, g.depuracion);
    r.ctor = ctor && f.intentos.is_empty();
    r.reducir(f);
    crate::decisiones::recuperar(g.m, f);
    Ok(())
}

pub fn nombres_genericos(m: &Modulo, tabla: usize, fila: u32) -> Vec<String> {
    let filas = m.genericos(tabla, fila);
    if filas.is_empty() {
        return vec![];
    }
    let mut r: Vec<String> = Vec::new();
    let d = if tabla == t::METHOD { m.duenio_metodo.get(fila as usize).copied().unwrap_or(0) } else { fila };
    // Los de un tipo contenedor se repiten en cada tipo interior, con el mismo nombre.
    if tabla == t::TYPEDEF && m.padre[d as usize] != 0 {
        r = nombres_genericos(m, tabla, m.padre[d as usize]);
        r.truncate(filas.len());
    }
    let ajenos: Vec<String> = if tabla == t::METHOD { nombres_genericos(m, t::TYPEDEF, d) } else { vec![] };
    for g in filas.iter().skip(r.len()) {
        let base = crate::nombres::id(m.meta.texto(t::GENERICPARAM, *g, 3));
        let mut s = base.clone();
        let mut k = 1;
        // Ni repetidos, ni como el tipo o un miembro suyo, ni tapando a los del tipo.
        while r.contains(&s) || ajenos.contains(&s) || tabla == t::TYPEDEF && es_miembro(m, d, &s) {
            k += 1;
            s = format!("{base}{k}");
        }
        r.push(s);
    }
    r
}

fn es_miembro(m: &Modulo, d: u32, s: &str) -> bool {
    crate::tipos::sin_aridad(&m.nom_def(d).nombre) == s
        || m.metodos_de(d).any(|f| m.meta.texto(t::METHOD, f, 3) == s)
        || m.campos_de(d).any(|f| m.meta.texto(t::FIELD, f, 1) == s)
        || m.propiedades.get(&d).cloned().unwrap_or(0..0).any(|p| m.meta.texto(t::PROPERTY, p, 1) == s)
        || m.eventos.get(&d).cloned().unwrap_or(0..0).any(|p| m.meta.texto(t::EVENT, p, 1) == s)
        || m.hijos[d as usize].iter().any(|h| crate::tipos::sin_aridad(&m.nom_def(*h).nombre) == s)
}

/// Nombres de los parámetros, siempre presentes y distintos.
pub fn nombres_params(m: &Modulo, fila: u32, n: usize) -> Vec<String> {
    let filas = m.filas_param(fila, n);
    // Un parámetro no puede llamarse como un argumento de tipo del propio método.
    let mut vistos: HashSet<String> = nombres_genericos(m, t::METHOD, fila).into_iter().collect();
    // El valor de un accesor se llama siempre `value` en C#; VB y F# le dan otros nombres.
    let accesor = m.meta.celda(t::METHOD, fila, 2) & 0x800 != 0 && ["set_", "add_", "remove_"].iter().any(|p| m.meta.texto(t::METHOD, fila, 3).rsplit('.').next().unwrap_or("").starts_with(p));
    if accesor {
        vistos.insert("value".to_string());
    }
    (1..=n)
        .map(|i| {
            if accesor && i == n {
                return "value".to_string();
            }
            let s = m.meta.texto(t::PARAM, filas[i], 2);
            let mut s = if s.is_empty() { format!("arg{}", i - 1) } else { crate::nombres::sanear(s) };
            while !vistos.insert(s.clone()) {
                s.push('_');
            }
            s
        })
        .collect()
}

/// Un fallo interno en un método no impide recuperar los demás.
pub fn decompilar(g: &Global, arch: &Arch, fila: u32) -> Result<Hecho, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match traducir(g, arch, fila, false) {
        // Un salto al interior de un bloque: se repite sin estructurar, con todas las etiquetas a la vista.
        Err(e) if e == crate::estructura::SALTO_OCULTO => traducir(g, arch, fila, true),
        x => x,
    })).unwrap_or_else(|e| {
        let s = e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
        Err(format!("error interno: {}", s.lines().next().unwrap_or("")))
    })
}

/// Variable de `catch` que también se usa fuera de él: el bloque recibe otra y la copia al entrar.
fn capturas_fuera(f: &mut Func, v: &mut Vec<Sent>) {
    let cuenta = |v: &[Sent], x: V| {
        let mut n = 0;
        recorrer_exprs(v, &mut |e| n += matches!(e.k, K::Var(y) | K::DirVar(y) if y == x) as usize);
        n
    };
    let mut vars: Vec<V> = Vec::new();
    recorrer_sents(v, &mut |s| {
        if let Sent::Intentar { capturas, .. } = s {
            vars.extend(capturas.iter().filter_map(|c| c.var));
        }
    });
    vars.sort_unstable();
    vars.dedup();
    for x in vars {
        let total = cuenta(v, x);
        let mut dentro = 0;
        recorrer_sents(v, &mut |s| {
            if let Sent::Intentar { capturas, .. } = s {
                for c in capturas.iter().filter(|c| c.var == Some(x)) {
                    dentro += cuenta(&c.cuerpo, x) + c.filtro.as_ref().map_or(0, |e| cuenta(&[Sent::Expr(e.clone())], x));
                }
            }
        });
        if total <= dentro {
            continue;
        }
        fn lista(l: &mut Vec<Sent>, f: &mut Func, x: V) {
            for s in l {
                if let Sent::Intentar { capturas, .. } = s {
                    for c in capturas.iter_mut().filter(|c| c.var == Some(x)) {
                        let t = c.tipo.clone().unwrap_or(Tipo::Objeto);
                        f.vars.push(Var { clase: ClaseVar::Pila, t: t.clone(), nombre: None, fijada: false, dir: false, ini: false });
                        let y = f.vars.len() as V - 1;
                        c.var = Some(y);
                        if let Some(e) = &mut c.filtro {
                            e.recorrer_mut(&mut |e| {
                                if e.es_var() == Some(x) {
                                    *e = Expr::var(y, t.clone());
                                }
                            });
                        }
                        let destino = Expr::var(x, f.vars[x as usize].t.clone());
                        c.cuerpo.insert(0, Sent::Expr(Expr { k: K::Asig(Box::new(destino), Box::new(Expr::var(y, t.clone()))), t }));
                    }
                }
                crate::ir::cada_lista_mut(s, &mut |l| lista(l, f, x));
            }
        }
        crate::ir::cada_cuerpo_mut(v, &mut |l| lista(l, f, x));
    }
}

fn traducir(g: &Global, arch: &Arch, fila: u32, plano: bool) -> Result<Hecho, String> {
    let m = g.m;
    let d = m.duenio_metodo[fila as usize];
    let c = Ctx { m, targs: vec![], margs: vec![] };
    let (mut f, mut v, asinc, itera) = cuerpo_arbol_(g, &c, fila, plano)?;
    let np = f.vars.iter().filter(|x| matches!(x.clase, ClaseVar::Param(_))).count();
    let nombres_p = nombres_params(m, fila, m.firma_metodo(fila).map_or(np, |f| f.params.len()));
    for x in f.vars.iter_mut().take(f.n_params) {
        if let ClaseVar::Param(i) = x.clase {
            x.nombre = nombres_p.get(i as usize).cloned();
        }
    }
    azucar::aplicar(g, &mut f, &mut v, asinc);
    capturas_fuera(&mut f, &mut v);
    crate::ctores::iniciales_tardias(m, &mut f, &mut v, m.es_valor(&m.tipo_propio(d)) == Some(true));
    let mut en_cadena: Vec<V> = Vec::new();
    if m.meta.texto(t::METHOD, fila, 3) == ".ctor" && m.es_valor(&m.tipo_propio(d)) != Some(true) {
        // Solo si la forma corriente no basta.
        let mut w = v.clone();
        guardas_ctor(&f, &mut w);
        if !cadena_simple(&f, &w) {
            en_cadena = crate::ctores::previas(m, &mut f, &mut v);
        }
    }
    let mut fijada = false;
    recorrer_exprs(&v, &mut |e| fijada |= matches!(e.k, K::Var(x) | K::DirVar(x) if f.vars[x as usize].fijada));
    if fijada {
        return Err("variable fijada (`pinned`) sin forma de «fixed»".into());
    }
    let ret = if itera { f.ret.args().first().cloned().unwrap_or(Tipo::Objeto) } else if asinc { crate::maquinas::ret_asinc(m, &f.ret) } else { f.ret.clone() };
    let mut espera = asinc;
    recorrer_exprs(&v, &mut |e| espera |= matches!(e.k, K::Espera(_)) || matches!(&e.k, K::Lambda(l) if l.asinc));
    recorrer_sents(&v, &mut |s| espera |= matches!(s, Sent::FuncLocal(l) if l.lambda.asinc));
    let mut a = Ajuste { m, vars: &f.vars, ret, error: None, inseguro: false, espera, metodo: fila, hueco: None };
    a.sents(&mut v);
    if let Some(e) = a.error {
        return Err(e);
    }
    let mut inseguro = a.inseguro || f.vars.iter().any(|v| v.t.alguno(&mut |x| matches!(x, Tipo::Ptr(_) | Tipo::Func(_))));
    azucar::incrementos(&mut f.vars, &mut v);
    let mut inis_estaticos: Vec<(u32, Expr)> = Vec::new();

    // Constructor estático formado solo por inicializadores.
    if m.meta.texto(t::METHOD, fila, 3) == ".cctor" && m.meta.celda(t::TYPEDEF, d, 0) & 0x100000 != 0 {
        let campo = |s: &Sent| match s {
            Sent::Expr(Expr { k: K::Asig(l, e), .. }) => match &l.k {
                K::Campo(None, c) if c.def != 0 && m.duenio_campo[c.def as usize] == d && !usa_locales(&f, e) => Some((c.def, (**e).clone())),
                _ => None,
            },
            _ => None,
        };
        if v.iter().all(|s| campo(s).is_some()) {
            inis_estaticos = v.drain(..).filter_map(|s| campo(&s)).collect();
        }
    }

    // Constructor de un registro estructura: asignaciones a sus propios campos.
    if m.meta.texto(t::METHOD, fila, 3) == ".ctor" && m.nom_def(d).valor == Some(true) && m.metodos_de(d).any(|x| m.meta.texto(t::METHOD, x, 3) == "PrintMembers") {
        let campo = |s: &Sent| match s {
            Sent::Expr(Expr { k: K::Asig(l, e), .. }) => match &l.k {
                K::Campo(Some(o), c) if matches!(o.k, K::Var(0)) && c.def != 0 && m.duenio_campo[c.def as usize] == d && !usa_locales(&f, e) && !e.usa(0) => Some((c.def, (**e).clone())),
                _ => None,
            },
            _ => None,
        };
        if v.iter().all(|s| campo(s).is_some()) {
            inis_estaticos = v.drain(..).filter_map(|s| campo(&s)).collect();
        }
    }

    // Finalizador: C# añade solo el `try … finally { base.Finalize(); }`.
    if m.meta.texto(t::METHOD, fila, 3) == "Finalize" && m.meta.celda(t::METHOD, fila, 2) & 0x40 != 0 && f.n_params == 1 {
        let base = |s: &Sent| matches!(s, Sent::Expr(Expr { k: K::Llamar { m, args, virt: false, .. }, .. }) if &*m.nombre == "Finalize" && args.len() == 1 && matches!(args[0].k, K::Var(0)));
        if let Some(Sent::Intentar { cuerpo, capturas, final_: Some(z), .. }) = v.first_mut() {
            if capturas.is_empty() && matches!(z.as_slice(), [s] if base(s)) {
                let c = std::mem::take(cuerpo);
                v.splice(..1, c);
            }
        }
        let mut queda = false;
        recorrer_sents(&v, &mut |s| queda |= base(s));
        if queda && m.info_def(d).clase == crate::api::Clase::Clase {
            return Err("llamada a «base.Finalize» fuera del «finally» de un finalizador".into());
        }
    }

    // Constructor: inicializadores de campo y llamada en cadena.
    let es_ctor = m.meta.texto(t::METHOD, fila, 3) == ".ctor";
    let mut previas: Vec<(u32, Expr)> = inis_estaticos;
    let mut cadena: Option<Expr> = None;
    let mut sin_base = false;
    let mut salidas: Vec<V> = en_cadena;
    if es_ctor && m.es_valor(&m.tipo_propio(d)) == Some(true) {
        // Estructura: `this = new X(...)` al empezar es la cadena `: this(...)`.
        if let Some(Sent::Expr(Expr { k: K::Asig(l, r), .. })) = v.first() {
            let este = matches!(&l.k, K::Var(0)) || matches!(&l.k, K::Deref(x) if matches!(x.k, K::Var(0)));
            if let (true, K::Nuevo(mm, args)) = (este, &r.k) {
                if mm.def != 0 && mm.def != fila && mm.decl.nom().is_some_and(|n| n.def == d) && !usa_locales(&f, r) && !args.iter().any(|a| a.usa(0)) {
                    let todos = std::iter::once((**l).clone()).chain(args.iter().cloned()).collect();
                    cadena = Some(Expr { k: K::Llamar { m: mm.clone(), virt: false, constr: None, args: todos, forma: 0 }, t: Tipo::Void });
                    v.remove(0);
                }
            }
        }
    }
    if es_ctor && m.es_valor(&m.tipo_propio(d)) != Some(true) {
        guardas_ctor(&f, &mut v);
        let mut resto = 0;
        recorrer_sents(&v, &mut |s| resto += llamada_ctor(&f, s) as usize);
        if resto > v.iter().filter(|s| llamada_ctor(&f, s)).count() {
            return Err("llamada condicional al constructor base".into());
        }
        // `object` no hace nada en su constructor: el orden respecto a él no se nota.
        let raiz = |s: &Sent| matches!(s, Sent::Expr(Expr { k: K::Llamar { m, args, .. }, .. }) if m.decl == Tipo::Objeto && args.len() == 1);
        let ini = |s: &Sent| matches!(s, Sent::Expr(Expr { k: K::Asig(l, e), .. }) if matches!(&l.k, K::Campo(Some(o), c) if matches!(o.k, K::Var(0)) && c.def != 0 && m.duenio_campo[c.def as usize] == d) && !usa_locales(&f, e));
        let donde = v.iter().position(|s| llamada_ctor(&f, s));
        if let Some(i) = donde.filter(|i| raiz(&v[*i]) && !v[..*i].iter().all(ini)) {
            v.remove(i);
        } else if let Some(i) = donde {
            sin_base = raiz(&v[i]);
            for s in &v[..i] {
                match s {
                    Sent::Expr(Expr { k: K::Asig(l, e), .. }) => match &l.k {
                        K::Campo(Some(o), c) if matches!(o.k, K::Var(0)) && c.def != 0 && m.duenio_campo[c.def as usize] == d && !usa_locales(&f, e) => previas.push((c.def, (**e).clone())),
                        _ => return Err("sentencias antes de la llamada al constructor base".into()),
                    },
                    _ => return Err("sentencias antes de la llamada al constructor base".into()),
                }
            }
            let Sent::Expr(e) = v.remove(i) else { unreachable!() };
            v.drain(..i);
            if usa_locales(&f, &e) {
                // Las que se estrenan como argumento `out` se declaran ahí mismo y valen en todo el cuerpo.
                e.recorrer(&mut |x| {
                    if let K::DirVar(x) = x.k {
                        if matches!(f.vars[x as usize].clase, ClaseVar::Local(_)) && !salidas.contains(&x) {
                            salidas.push(x);
                        }
                    }
                });
                let ajena = e.alguna(&mut |x| matches!(x.k, K::Var(v) if !matches!(f.vars[v as usize].clase, ClaseVar::Param(_) | ClaseVar::This) && !salidas.contains(&v) && !en_lambda(&e, v)));
                if ajena || !previas.is_empty() && salidas.iter().any(|x| previas.iter().any(|p| p.1.usa(*x))) {
                    return Err("la llamada al constructor base usa variables intermedias".into());
                }
            }
            cadena = Some(e);
        }
    }

    declarar_en_lambdas(m, &mut v, &f.vars);
    let salida: Vec<bool> = m.firma_metodo(fila).map(|s| m.modos_def(fila, &s).0.iter().map(|x| *x == crate::api::Modo::Out).collect()).unwrap_or_default();
    let fuera = declarar(m, &mut v, &f.vars, &salida, &salidas)?;
    // Los inicializadores y la cadena también pueden llevar lambdas con variables propias.
    let mut sueltas: Vec<Sent> = previas.iter().map(|p| Sent::Expr(p.1.clone())).chain(cadena.take().map(Sent::Expr)).collect();
    declarar_en_lambdas(m, &mut sueltas, &f.vars);

    crate::estructura::saltos_validos(&v)?;
    let gt = nombres_genericos(m, t::TYPEDEF, d);
    let gm = nombres_genericos(m, t::METHOD, fila);
    // Sí como uno de los del tipo: en ese caso lo tapa.
    let mut reservados: HashSet<String> = gt.iter().filter(|x| !nombres_p.contains(x)).chain(&gm).cloned().collect();
    recorrer_sents(&v, &mut |s| {
        if let Sent::FuncLocal(l) = s {
            reservados.insert(l.nombre.clone());
        }
    });
    // Una local no puede llamarse como un miembro que el cuerpo usa sin calificar por nombre simple.
    let corte = v.len();
    v.append(&mut sueltas);
    let nombres = nombrar(m, &v, &f.vars, &reservados);
    let mut resto = v.split_off(corte).into_iter().filter_map(|s| if let Sent::Expr(e) = s { Some(e) } else { None });
    for (p, e) in previas.iter_mut().zip(&mut resto) {
        p.1 = e;
    }
    let cadena = resto.next();
    let tp = Tipador { m, n: g.n, arch, gt, gm };
    let mut e = Emi::nuevo(&tp, &f.vars, nombres, d, fila);
    if !fuera.is_empty() {
        g.fuera.lock().unwrap_or_else(|e| e.into_inner()).extend(fuera.iter().cloned());
    }
    e.fuera = fuera;
    // Una función local tapa a los métodos de su nombre.
    recorrer_sents(&v, &mut |s| {
        if let Sent::FuncLocal(l) = s {
            e.ocupados.insert(l.nombre.clone());
        }
    });
    e.en_ctor = es_ctor || m.meta.texto(t::METHOD, fila, 3) == ".cctor";
    let mut h = Hecho { asinc, notas: std::mem::take(&mut f.notas), ..Default::default() };
    for (c, x) in &previas {
        let s = e.expr(x);
        h.inis_con_params |= x.alguna(&mut |y| matches!(y.k, K::Var(v) | K::DirVar(v) if (v as usize) < f.n_params && matches!(f.vars[v as usize].clase, ClaseVar::Param(_))));
        h.inis.push((*c, s));
    }
    if let Some(Expr { k: K::Llamar { m: mm, args, .. }, .. }) = &cadena {
        let propio = mm.decl.nom().is_some_and(|n| n.def == d);
        h.cadena_this = propio;
        if propio || args.len() > 1 {
            // Las de un patrón (`x is T t`) se declaran solas.
            e.estreno = salidas.iter().copied().filter(|x| !args.iter().any(|a| a.alguna(&mut |y| matches!(y.k, K::Es(_, _, Some(v)) if v == *x)))).collect();
            let a = e.argumentos(mm, &args[1..], 0);
            if !e.estreno.is_empty() {
                return Err("la llamada al constructor base usa variables intermedias".into());
            }
            h.cadena = Some(format!("{}({a})", if propio { "this" } else { "base" }));
        }
    }
    let mut o = String::new();
    e.lista(&v, &mut o);
    if let Some(x) = e.error {
        return Err(x);
    }
    for x in &e.desconocidos {
        h.notas.push(format!("dependencia desconocida: no se distingue «ref» de «out» en {x}"));
    }
    // Campos `readonly` que se asignan fuera de los constructores: C# solo lo admite en un accesor `init`.
    if m.meta.texto(t::METHOD, fila, 3) != ".ctor" && m.meta.texto(t::METHOD, fila, 3) != ".cctor" {
        let mut v2 = Vec::new();
        recorrer_exprs(&v, &mut |x| {
            if let K::Asig(l, _) | K::AsigOp(_, l, ..) | K::IncDec(l, ..) = &x.k {
                if let K::Campo(_, c) = &l.k {
                    if c.def != 0 && m.meta.celda(t::FIELD, c.def, 0) & 0x20 != 0 {
                        v2.push(c.def);
                    }
                }
            }
        });
        if !v2.is_empty() {
            let init = m.firma_metodo(fila).is_some_and(|s| matches!(&s.ret, Tipo::Mod(_, n, _) if &*n.nombre == "IsExternalInit"));
            let p = m.accesores.get(&fila).filter(|a| init && a.1 == t::PROPERTY).map_or(0, |a| a.2);
            g.lectura_rota.lock().unwrap_or_else(|e| e.into_inner()).extend(v2.into_iter().map(|c| (p, c)));
        }
    }
    if !e.init_sueltos.is_empty() {
        g.init_sueltos.lock().unwrap_or_else(|e| e.into_inner()).extend(e.init_sueltos.iter().copied());
    }
    h.gotos = o.matches("goto L").count();
    h.vacio = v.is_empty();
    h.texto = o;
    h.sin_base = sin_base;
    h.opacas = f.opacas;
    h.colas = f.colas;
    h.movible = h.inis_con_params && cadena.as_ref().is_some_and(|c| matches!(&c.k, K::Llamar { m: b, args, .. } if previas.iter().all(|(_, x)| pura(x)) && sin_fuga(m, b, 0, false) || args[1..].iter().all(pura) && sin_fuga(m, b, 0, true)));
    // Referencias a miembros ocultos.
    let mut refs: HashSet<(usize, u32)> = HashSet::new();
    let mut ver = |e: &Expr| refs_de(m, e, &mut refs);
    recorrer_exprs(&v, &mut ver);
    previas.iter().for_each(|p| p.1.recorrer(&mut ver));
    if let Some(c) = &cadena {
        c.recorrer(&mut ver);
    }
    let mut usadas = vec![false; f.vars.len()];
    crate::ir::cada_var_mut(&mut v, &mut |x| usadas[*x as usize] = true);
    for (x, _) in f.vars.iter().zip(&usadas).filter(|x| *x.1) {
        refs_tipo(&x.t, &mut refs);
    }
    let mut r: Vec<_> = refs.into_iter().collect();
    r.sort_unstable();
    h.refs = r;
    inseguro |= h.texto.contains("stackalloc") && h.texto.contains('*');
    h.espera = espera;
    h.bloque_inseguro = espera && (inseguro || h.texto.contains("unsafe\n"));
    h.inseguro = inseguro && !espera;
    Ok(h)
}

pub fn refs_tipo(ti: &Tipo, r: &mut HashSet<(usize, u32)>) {
    ti.alguno(&mut |x| {
        if let Tipo::N(n, _) = x {
            let mut n = Some(n);
            while let Some(x) = n {
                if x.def != 0 {
                    r.insert((t::TYPEDEF, x.def));
                }
                n = x.padre.as_ref();
            }
        }
        false
    });
}

fn refs_de(m: &Modulo, e: &Expr, r: &mut HashSet<(usize, u32)>) {
    let metodo = |x: &crate::modulo::RefMetodo, r: &mut HashSet<(usize, u32)>| {
        if x.def != 0 && x.decl != Tipo::Nulo {
            r.insert((t::METHOD, x.def));
        }
        refs_tipo(&x.decl, r);
        x.gen_args.iter().for_each(|t| refs_tipo(t, r));
    };
    let _ = m;
    match &e.k {
        K::Llamar { m, .. } | K::Prop { m, .. } | K::Nuevo(m, _) | K::DirFunc(m, _) | K::TokMetodo(m) => metodo(m, r),
        K::Campo(_, f) | K::DirCampo(_, f) | K::TokCampo(f) => {
            if f.def != 0 {
                r.insert((t::FIELD, f.def));
            }
            refs_tipo(&f.decl, r);
        }
        K::TokTipo(x) | K::TipoDe(x) | K::TamDe(x) | K::Es(_, x, _) | K::EsInst(_, x) => refs_tipo(x, r),
        _ => {}
    }
    refs_tipo(&e.t, r);
}

/// Comprobaciones previas a la llamada al otro constructor, que solo pueden venir de sus argumentos:
/// `if (c) throw e; base(a)` y `if (c) { base(a); return; } throw e;` → `base(c ? a : throw e)`.
/// ¿Se escribe tal cual: campos sin variables y la llamada con argumentos sin asignaciones?
fn cadena_simple(f: &Func, v: &[Sent]) -> bool {
    let Some(i) = v.iter().position(|s| llamada_ctor(f, s)) else {
        let mut n = 0;
        recorrer_sents(v, &mut |s| n += llamada_ctor(f, s) as usize);
        return n == 0;
    };
    let Sent::Expr(c) = &v[i] else { return true };
    if matches!(&c.k, K::Llamar { m, args, .. } if m.decl == Tipo::Objeto && args.len() == 1) {
        return true;
    }
    v[..i].iter().all(|s| matches!(s, Sent::Expr(Expr { k: K::Asig(l, e), .. }) if matches!(&l.k, K::Campo(Some(o), _) if matches!(o.k, K::Var(0))) && !usa_locales(f, e)))
        && !c.alguna(&mut |x| matches!(x.k, K::Var(v) if usa_locales(f, x) && !en_lambda(c, v) && !c.alguna(&mut |y| matches!(y.k, K::DirVar(w) if w == v))))
}

fn guardas_ctor(f: &Func, v: &mut Vec<Sent>) {
    let lanza = |v: &[Sent]| match v {
        [Sent::Lanzar(Some(e))] => Some(e.clone()),
        _ => None,
    };
    // Sin variables intermedias: la llamada tiene que caber en una expresión.
    if let Some(Sent::Si(c, a, z)) = v.first() {
        let (dentro, fuera, si) = if a.iter().any(|s| llamada_ctor(f, s)) { (a, z, true) } else { (z, a, false) };
        if dentro.first().is_some_and(|s| llamada_ctor(f, s)) {
            let e = if fuera.is_empty() { lanza(&v[1..]).filter(|_| !crate::estructura::completa(dentro)) } else { lanza(fuera) };
            if let Some(e) = e {
                let mut cuerpo = dentro.clone();
                let c = c.clone();
                let sola = fuera.is_empty() || v.len() == 1;
                if con_guarda(&mut cuerpo[0], c, e, si) {
                    if let (true, Some(Sent::Volver(None))) = (sola, cuerpo.last()) {
                        cuerpo.pop();
                    }
                    let cola = if sola { vec![] } else { v.split_off(1) };
                    *v = cuerpo;
                    v.extend(cola);
                }
            }
        }
    }
    // La misma guarda tras otras sentencias, con la llamada en la rama que sigue.
    if let Some(i) = v.iter().position(|s| matches!(s, Sent::Si(_, a, z) if a.iter().chain(z).any(|s| llamada_ctor(f, s)))).filter(|i| *i > 0 && !v[..*i].iter().any(|s| llamada_ctor(f, s))) {
        if let Sent::Si(c, a, z) = &v[i] {
            let (dentro, fuera, si) = if a.iter().any(|s| llamada_ctor(f, s)) { (a, z, true) } else { (z, a, false) };
            // `if (c) { base(…); …; return; } throw e;`
            let detras = fuera.is_empty() && !crate::estructura::completa(dentro) && lanza(&v[i + 1..]).is_some();
            if detras || lanza(fuera).is_some() {
                let c = if si { crate::importar::negar(c.clone()) } else { c.clone() };
                let (mut dentro, fuera) = (dentro.clone(), if detras { v.split_off(i + 1) } else { fuera.clone() });
                if i + 1 == v.len() && matches!(dentro.last(), Some(Sent::Volver(None))) {
                    dentro.pop();
                }
                v.splice(i..=i, std::iter::once(Sent::Si(c, fuera, vec![])).chain(dentro));
            }
        }
    }
    let Some(mut i) = v.iter().position(|s| llamada_ctor(f, s)) else { return };
    let es_temp = |x: V| f.vars[x as usize].clase == ClaseVar::Pila && !f.vars[x as usize].dir;
    while i > 0 {
        // `t = X; base(… t …)`: el valor vuelve a su sitio si antes que él solo se leen parámetros.
        if let Sent::Expr(Expr { k: K::Asig(l, x), .. }) = &v[i - 1] {
            let Some(t) = l.es_var().filter(|t| es_temp(*t)) else { return };
            if contar_en(v, t) != 2 || !crate::reducir::efectos(x, &f.vars).escribe_v.is_empty() {
                return;
            }
            let mut x = Some((**x).clone());
            let Sent::Expr(e) = &mut v[i] else { return };
            if e.contar(t) != 1 || primera(f, e, &|n| n.es_var() == Some(t), &mut |n| *n = x.take().unwrap_or(Expr::nulo())) != Paso::Hecho {
                return;
            }
            v.remove(i - 1);
            i -= 1;
            continue;
        }
        let Sent::Si(c, a, z) = &v[i - 1] else { return };
        let (Some(e), true) = (lanza(a), z.is_empty()) else { return };
        let c = c.clone();
        let Sent::Expr(llamada) = &mut v[i] else { return };
        // Con temporales pendientes la comprobación va después de ellos: en la primera lectura de un parámetro.
        if llamada.alguna(&mut |n| n.es_var().is_some_and(es_temp)) {
            let es_param = |n: &Expr| matches!(n.k, K::Var(p) if matches!(f.vars[p as usize].clase, ClaseVar::Param(_))) && !n.t.es_ref();
            let mut poner = |n: &mut Expr| {
                let x = n.tomar();
                let t = x.t.clone();
                let l = Box::new(Expr { k: K::LanzarE(Box::new(e.clone())), t: t.clone() });
                let nulo = matches!(&c.k, K::Cmp(Cmp::Igual, a, b, _) if a.es_var() == x.es_var() && matches!(b.k, K::Nulo));
                let k = if nulo { K::Coalesce(Box::new(x), l) } else { K::Cond(Box::new(c.clone()), l, Box::new(x)) };
                *n = Expr { k, t };
            };
            if primera(f, llamada, &es_param, &mut poner) != Paso::Hecho {
                return;
            }
        } else if !con_guarda(&mut v[i], c, e, false) {
            return;
        }
        v.remove(i - 1);
        i -= 1;
    }
}
#[derive(PartialEq)]
enum Paso {
    Hecho,
    Sigue,
    Alto,
}
/// Aplica `f2` al primer nodo buscado en orden de evaluación, si antes solo hay lecturas de parámetros,
/// constantes y temporales de la pila, y se evalúa siempre.
fn primera(f: &Func, e: &mut Expr, busca: &dyn Fn(&Expr) -> bool, f2: &mut dyn FnMut(&mut Expr)) -> Paso {
    if busca(e) {
        f2(e);
        return Paso::Hecho;
    }
    let solo_uno = match &e.k {
        K::Var(v) => return if f.vars[*v as usize].dir { Paso::Alto } else { Paso::Sigue },
        K::Int(_) | K::R4(_) | K::R8(_) | K::Cad(_) | K::Nulo | K::Crudo(_) => return Paso::Sigue,
        K::Llamar { .. } | K::Prop { .. } | K::Nuevo(..) | K::Bin(..) | K::Cmp(..) | K::Cast(_) | K::CastCs(..) | K::Conv(..) | K::Caja(_) => false,
        K::Cond(..) | K::Coalesce(..) => true,
        _ => return Paso::Alto,
    };
    let mut r = Paso::Sigue;
    let mut n = 0;
    e.cada_hijo_mut(&mut |h| {
        if r == Paso::Sigue && !(solo_uno && n > 0) {
            r = primera(f, h, busca, f2);
        }
        n += 1;
    });
    // El propio nodo ya hace algo: lo que venga después no puede adelantarse.
    if r == Paso::Sigue { Paso::Alto } else { r }
}

/// Mete la comprobación en el primer argumento, que es lo primero que se evalúa.
fn con_guarda(s: &mut Sent, c: Expr, e: Expr, si: bool) -> bool {
    let Sent::Expr(Expr { k: K::Llamar { args, m, .. }, .. }) = s else { return false };
    if args.len() < 2 || m.params[0].es_ref() {
        return false;
    }
    let t = m.params[0].limpio();
    let a = args[1].tomar();
    let l = Expr { k: K::LanzarE(Box::new(e)), t: t.clone() };
    let (x, y) = if si { (a, l) } else { (l, a) };
    args[1] = Expr { k: K::Cond(Box::new(c), Box::new(x), Box::new(y)), t };
    true
}

fn llamada_ctor(f: &Func, s: &Sent) -> bool {
    match s {
        Sent::Expr(Expr { k: K::Llamar { m, args, .. }, .. }) => &*m.nombre == ".ctor" && matches!(args.first(), Some(Expr { k: K::Var(v), .. }) if f.vars[*v as usize].clase == ClaseVar::This),
        _ => false,
    }
}

fn usa_locales(f: &Func, e: &Expr) -> bool {
    e.alguna(&mut |x| match x.k {
        K::Var(v) | K::DirVar(v) => !matches!(f.vars[v as usize].clase, ClaseVar::Param(_) | ClaseVar::This) && !en_lambda(e, v),
        _ => false,
    })
}
/// ¿La variable pertenece a una lambda contenida en la expresión?
fn en_lambda(e: &Expr, v: V) -> bool {
    let mut fuera = false;
    let mut dentro = false;
    fn ir(e: &Expr, v: V, fuera: &mut bool, dentro: &mut bool) {
        if let K::Lambda(l) = &e.k {
            if l.params.contains(&v) || contar_en(&l.cuerpo, v) > 0 {
                *dentro = true;
            }
            return;
        }
        if e.menciona(v) {
            *fuera = true;
        }
        e.cada_hijo(&mut |h| ir(h, v, fuera, dentro));
    }
    ir(e, v, &mut fuera, &mut dentro);
    dentro && !fuera
}

/// Desensamblado comentado para lo que no se pudo traducir.
pub fn desensamblar(m: &Modulo, fila: u32) -> String {
    use il::Oper;
    let c = match cuerpo_il(m, fila) {
        Ok(c) => c,
        Err(e) => return format!("// {e}\n"),
    };
    let mut s = String::new();
    let tok = |x: u32| -> String {
        match (x >> 24) as usize {
            t::TYPEDEF | t::TYPEREF | t::TYPESPEC => describir_tipo(&m.token_tipo(x)),
            0x70 => {
                let u = m.meta.cadena_usuario(x & 0xffffff);
                crate::emision::cadena(&u)
            }
            _ => {
                if let Some(r) = m.metodo(x) {
                    format!("{}::{}({})", describir_tipo(&r.decl), r.nombre.escape_debug(), r.params.iter().map(describir_tipo).collect::<Vec<_>>().join(", "))
                } else if let Some(f) = m.campo(x) {
                    format!("{} {}::{}", describir_tipo(&f.tipo), describir_tipo(&f.decl), f.nombre.escape_debug())
                } else {
                    format!("token 0x{x:08x}")
                }
            }
        }
    };
    for h in &c.manejadores {
        s.push_str(&format!("// .try IL_{:04x}-IL_{:04x} {:?} IL_{:04x}-IL_{:04x}\n", h.ini, h.fin, h.clase, h.man_ini, h.man_fin));
    }
    for i in &c.instrs {
        let a = match i.arg {
            Oper::Nada => String::new(),
            Oper::Int(n) => format!(" {n}"),
            Oper::R4(x) => format!(" {x:?}"),
            Oper::R8(x) => format!(" {x:?}"),
            Oper::Salto(p) => format!(" IL_{p:04x}"),
            Oper::Token(x) => format!(" {}", tok(x)),
            Oper::Tabla(k) => format!(" ({})", c.tablas[k as usize].iter().map(|p| format!("IL_{p:04x}")).collect::<Vec<_>>().join(", ")),
        };
        s.push_str(&format!("// IL_{:04x}: {}{a}\n", i.pos, il::mnemonico(i.op)).replace(['\u{85}', '\u{2028}', '\u{2029}'], "?"));
    }
    if let Some(e) = &c.error {
        s.push_str(&format!("// {e}\n"));
    }
    s
}

pub fn describir_tipo(ti: &Tipo) -> String {
    match ti {
        Tipo::N(n, a) => {
            let s = n.completo().escape_debug().to_string();
            if a.is_empty() { s } else { format!("{s}<{}>", a.iter().map(describir_tipo).collect::<Vec<_>>().join(", ")) }
        }
        Tipo::Ptr(x) => format!("{}*", describir_tipo(x)),
        Tipo::Ref(x) => format!("{}&", describir_tipo(x)),
        Tipo::Mat(x, r) => format!("{}[{}]", describir_tipo(x), ",".repeat((*r as usize).saturating_sub(1))),
        Tipo::Var(i) => format!("!{i}"),
        Tipo::MVar(i) => format!("!!{i}"),
        Tipo::Mod(_, _, x) => describir_tipo(x),
        _ => crate::nombres::palabra(ti).into(),
    }
}
