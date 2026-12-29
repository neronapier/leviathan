//! Reparto en archivos, directivas `using` y archivo de proyecto.

use crate::renombrar::{Pedidos, Rechazos};
use crate::api::api;
use crate::clases::{Estadistica, ensamblado, escribir, tipo_oculto};
use crate::meta::t;
use crate::metodo::Global;
use crate::modulo::{Modulo, ValorAttr};
use crate::nombres::{Arch, Nombres, id, sanear};
use crate::tipos::*;
use lev_comun::{Archivo, Salida};
use rayon::prelude::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

struct Espacios {
    /// Espacio → nombres simples con aridad de los tipos del módulo.
    propios: HashMap<Arc<str>, HashSet<(String, usize)>>,
    todos: HashSet<String>,
}

fn espacio(ns: &str) -> String {
    ns.split('.').map(id).collect::<Vec<_>>().join(".")
}

impl Espacios {
    fn nuevo(m: &Modulo, n: &Nombres) -> Espacios {
        let mut propios: HashMap<Arc<str>, HashSet<(String, usize)>> = HashMap::new();
        let mut todos = HashSet::new();
        for d in 1..=m.n_tipos() {
            if m.padre[d as usize] == 0 {
                let x = m.nom_def(d);
                propios.entry(x.ns.clone()).or_default().insert((n.tipo[d as usize].clone(), x.aridad()));
            }
        }
        // Tipos de otras dependencias que el módulo nombra en alguna parte: también compiten por el nombre simple.
        for r in m.nombres_ref() {
            if r.def == 0 && !r.ns.is_empty() && r.padre.is_none() {
                propios.entry(r.ns.clone()).or_default().insert((sanear(sin_aridad(&r.nombre)), r.aridad()));
            }
        }
        for ns in propios.keys().map(|s| &**s).chain(api().por_ns.keys().map(|s| &**s)) {
            let mut p = 0;
            while let Some(i) = ns[p..].find('.') {
                todos.insert(ns[..p + i].to_string());
                p += i + 1;
            }
            todos.insert(ns.to_string());
        }
        Espacios { propios, todos }
    }
    fn tiene(&self, ns: &str, nombre: &str, aridad: usize) -> bool {
        if self.propios.get(ns).is_some_and(|s| s.contains(&(nombre.to_string(), aridad))) {
            return true;
        }
        let c = if aridad == 0 { nombre.to_string() } else { format!("{nombre}`{aridad}") };
        api().por_ns.get(ns).is_some_and(|v| v.iter().any(|x| **x == *c))
    }
}

/// Miembros visibles desde los tipos del archivo que podrían tapar el nombre simple de un tipo.
fn tapados(m: &Modulo, n: &Nombres, d: u32) -> HashMap<String, Option<Tipo>> {
    let mut r: HashMap<String, Option<Tipo>> = HashMap::new();
    let mut pon = |s: String, t: Option<Tipo>| {
        r.entry(s).and_modify(|x| if *x != t { *x = None }).or_insert(t);
    };
    let mut cola = vec![d];
    let mut vistos = HashSet::new();
    let mut externos = vec![];
    while let Some(x) = cola.pop() {
        if !vistos.insert(x) {
            continue;
        }
        cola.extend(&m.hijos[x as usize]);
        for h in &m.hijos[x as usize] {
            pon(n.tipo[*h as usize].clone(), None);
        }
        for g in m.genericos(t::TYPEDEF, x) {
            pon(sanear(m.meta.texto(t::GENERICPARAM, *g, 3)), None);
        }
        for f in m.metodos_de(x) {
            pon(n.metodo[f as usize].clone(), None);
            for g in m.genericos(t::METHOD, f) {
                pon(sanear(m.meta.texto(t::GENERICPARAM, *g, 3)), None);
            }
        }
        for f in m.campos_de(x) {
            pon(n.campo[f as usize].clone(), Some(m.tipo_campo(f).limpio()));
        }
        for p in m.propiedades.get(&x).cloned().unwrap_or(0..0) {
            pon(sanear(m.meta.texto(t::PROPERTY, p, 1)), m.firma_propiedad(p).map(|f| f.ret.limpio()));
        }
        for e in m.eventos.get(&x).cloned().unwrap_or(0..0) {
            pon(sanear(m.meta.texto(t::EVENT, e, 1)), None);
        }
        let i = m.info_def(x);
        for b in i.base.iter() {
            match b.nom() {
                Some(b) if b.def != 0 => cola.push(b.def),
                _ => externos.push(b.clone()),
            }
        }
    }
    let mut i = 0;
    while i < externos.len() && i < 200 {
        if let Some(x) = m.info(&externos[i]) {
            for k in x.metodos.keys() {
                pon(k.strip_prefix("get_").or(k.strip_prefix("set_")).unwrap_or(k).to_string(), None);
            }
            for c in &x.campos {
                pon(c.nombre.to_string(), None);
            }
            externos.extend(x.base.clone());
        }
        i += 1;
    }
    r
}

/// Sustituye las marcas de tipo por nombres y antepone los `using`.
fn cerrar(e: &Espacios, n: &Nombres, arch: &Arch, texto: &str, ns: &str, tapa: &HashMap<String, Option<Tipo>>, anulable: bool) -> String {
    let refs = arch.refs.lock().unwrap_or_else(|e| e.into_inner());
    let simple = |x: &Nom| if x.def != 0 { n.tipo[x.def as usize].clone() } else { sanear(sin_aridad(&x.nombre)) };
    let mut grupos: HashMap<(String, usize), Vec<usize>> = HashMap::new();
    for (i, r) in refs.iter().enumerate() {
        grupos.entry((simple(r), r.aridad())).or_default().push(i);
    }
    let mut cadena_ns: Vec<&str> = vec![ns];
    let mut x = ns;
    while let Some(i) = x.rfind('.') {
        x = &x[..i];
        cadena_ns.push(x);
    }
    if !ns.is_empty() {
        cadena_ns.push("");
    }
    let mut imp: BTreeSet<Arc<str>> = refs.iter().map(|r| r.ns.clone()).chain(arch.usos.lock().unwrap_or_else(|e| e.into_inner()).iter().cloned()).filter(|s| !s.is_empty()).collect();
    let importados: Vec<Arc<str>> = imp.iter().cloned().collect();
    let mut nombres: Vec<String> = Vec::with_capacity(refs.len());
    let mut usados: HashSet<Arc<str>> = arch.usos.lock().unwrap_or_else(|e| e.into_inner()).clone();
    for r in refs.iter() {
        let s = simple(r);
        let k = r.aridad();
        let mut ok = grupos[&(s.clone(), k)].iter().all(|j| *refs[*j] == **r || (refs[*j].ns != r.ns && cadena_ns.contains(&&*r.ns) && !cadena_ns.contains(&&*refs[*j].ns)));
        if let Some(t) = tapa.get(&s) {
            // «Color Color»: si el miembro es de ese mismo tipo, C# lo resuelve.
            ok &= matches!(t, Some(Tipo::N(q, _)) if **q == **r) && k == 0;
        }
        if ok {
            let mut hallado = false;
            for c in &cadena_ns {
                if *c == &*r.ns {
                    hallado = true;
                    break;
                }
                if e.tiene(c, &s, k) || e.todos.contains(&if c.is_empty() { s.clone() } else { format!("{c}.{s}") }) {
                    ok = false;
                    break;
                }
            }
            if ok && !hallado {
                ok = !importados.iter().any(|i| **i != *r.ns && !cadena_ns.contains(&&**i) && e.tiene(i, &s, k));
            }
        }
        if ok {
            usados.insert(r.ns.clone());
            nombres.push(id(&s));
        } else if r.ns.is_empty() {
            nombres.push(format!("global::{}", id(&s)));
        } else {
            nombres.push(format!("global::{}.{}", espacio(&r.ns), id(&s)));
        }
    }
    imp.retain(|i| usados.contains(i) && !cadena_ns.contains(&&**i));
    let mut o = String::with_capacity(texto.len() * 5 / 4);
    let mut lista: Vec<_> = imp.into_iter().collect();
    lista.sort_by_key(|s| (!(&**s == "System" || s.starts_with("System.")), s.clone()));
    for i in &lista {
        o.push_str(&format!("using {};\n", espacio(i)));
    }
    if !lista.is_empty() {
        o.push('\n');
    }
    if anulable {
        o.insert_str(0, "#nullable enable annotations\n\n");
    }
    if !ns.is_empty() {
        o.push_str(&format!("namespace {};\n\n", espacio(ns)));
    }
    let mut resto = texto;
    while let Some(i) = resto.find('\u{1}') {
        o.push_str(&resto[..i]);
        let Some(j) = resto[i..].find('\u{2}') else { break };
        if let Some(s) = resto[i + 1..i + j].parse::<usize>().ok().and_then(|k| nombres.get(k)) {
            // Tras `global::` los atributos también se acortan, así que basta el nombre.
            o.push_str(s);
        }
        resto = &resto[i + j + 1..];
    }
    o.push_str(resto);
    o
}

fn origen(m: &Modulo) -> Option<&'static str> {
    let refs = m.ensamblados_ref();
    if refs.iter().any(|r| r.0 == "FSharp.Core") || (1..=m.n_tipos()).any(|d| m.tiene_attr(t::TYPEDEF, d, "CompilationMappingAttribute")) || m.tiene_attr(t::ASSEMBLY, 1, "FSharpInterfaceDataVersionAttribute") {
        return Some("F#");
    }
    let vb = refs.iter().any(|r| r.0 == "Microsoft.VisualBasic" || r.0 == "Microsoft.VisualBasic.Core");
    let propio = (1..=m.n_tipos()).any(|d| {
        let n = m.nom_def(d);
        &*n.nombre == "MyProject" || m.tiene_attr(t::TYPEDEF, d, "StandardModuleAttribute")
    });
    if propio || (vb && (1..=m.n_tipos()).any(|d| m.nom_def(d).nombre.contains("_Closure$"))) {
        return Some("VB.NET");
    }
    None
}

/// Construcciones del lenguaje de origen que C# no tiene y cómo quedan.
fn sin_equivalente(m: &Modulo, origen: &str) -> Option<String> {
    let me = &m.meta;
    let mut v: Vec<String> = Vec::new();
    let mut pon = |n: usize, que: &str| {
        if n > 0 {
            v.push(format!("{n} {que}"));
        }
    };
    let tipos = |f: &dyn Fn(u32) -> bool| (2..=m.n_tipos()).filter(|d| f(*d)).count();
    // Referencias a miembros de un tipo ajeno.
    let citas = |tipo: &str, miembro: Option<&str>| {
        (1..=me.filas(t::MEMBERREF)).filter(|f| matches!(me.codificada(t::MEMBERREF, *f, 0), (t::TYPEREF, r) if me.texto(t::TYPEREF, r, 1) == tipo) && miembro.is_none_or(|n| me.texto(t::MEMBERREF, *f, 1) == n)).count()
    };
    if origen == "F#" {
        // CompilationMappingAttribute: 1 = unión, 2 = registro, 7 = módulo.
        let clase = |d: u32, k: i64| matches!(m.attr(t::TYPEDEF, d, "CompilationMappingAttribute").and_then(|a| a.fijos.into_iter().next()), Some(ValorAttr::Entero(_, x)) if x & 31 == k);
        pon(tipos(&|d| clase(d, 1)), "uniones discriminadas (clases con `Tag` y una subclase por caso)");
        pon(tipos(&|d| clase(d, 2)), "registros (clases con sus métodos de igualdad a la vista)");
        pon(tipos(&|d| clase(d, 7)), "módulos (clases estáticas)");
        pon(tipos(&|d| m.info_def(d).base.as_ref().and_then(|b| b.nom()).is_some_and(|n| n.nombre.starts_with("FSharpFunc`") || n.nombre.starts_with("OptimizedClosures"))), "funciones de F# (clases derivadas de `FSharpFunc`)");
        pon(tipos(&|d| m.info_def(d).base.as_ref().and_then(|b| b.nom()).is_some_and(|n| n.nombre.starts_with("GeneratedSequenceBase"))), "secuencias (máquinas de estados de FSharp.Core, sin rehacer como iteradores)");
        pon(tipos(&|d| m.info_def(d).interfaces.iter().any(|i| i.nom().is_some_and(|n| n.nombre.starts_with("IResumableStateMachine")))), "tareas (máquinas de estados de FSharp.Core, sin rehacer como `await`)");
    } else {
        pon(tipos(&|d| m.tiene_attr(t::TYPEDEF, d, "StandardModuleAttribute")), "módulos (clases estáticas: sus miembros ya no se ven sin el nombre del módulo)");
        let con_params = (1..=me.filas(t::PROPERTYMAP)).map(|f| {
            let d = me.celda(t::PROPERTYMAP, f, 0);
            let indice = crate::importar::indizador(m, &m.tipo_propio(d));
            me.rango(t::PROPERTYMAP, f, 1, t::PROPERTY).filter(|p| m.firma_propiedad(*p).is_some_and(|x| !x.params.is_empty()) && indice.as_deref() != Some(me.texto(t::PROPERTY, *p, 1))).count()
        }).sum();
        pon(con_params, "propiedades con parámetros (métodos `get_X` y `set_X`)");
        pon(citas("NewLateBinding", None), "operaciones de enlace tardío (llamadas a `NewLateBinding`)");
        pon(citas("LikeOperator", None) + citas("Operators", Some("LikeString")), "formas de `Like` (llamadas a la biblioteca de VB)");
        pon(citas("ProjectData", Some("CreateProjectError")), "usos de `On Error` o `Resume` (saltos con `ProjectData`)");
        pon(citas("StaticLocalInitFlag", None), "variables `Static` locales (campos con su bandera de inicio)");
    }
    (!v.is_empty()).then(|| format!("sin equivalente en C#, escrito con lo que hay debajo: {}", v.join("; ")))
}

fn csproj(m: &Modulo, inseguro: bool, notas: &mut Vec<String>) -> String {
    let me = &m.meta;
    let asm = me.texto(t::ASSEMBLY, 1, 7);
    let marco = match m.attr(t::ASSEMBLY, 1, "TargetFrameworkAttribute").and_then(|a| a.fijos.into_iter().next()) {
        Some(ValorAttr::Cadena(Some(s))) => {
            let v = s.split("Version=v").nth(1).unwrap_or("").to_string();
            if s.starts_with(".NETCoreApp") {
                let mayor: u32 = v.split('.').next().and_then(|x| x.parse().ok()).unwrap_or(0);
                if mayor >= 5 { format!("net{v}") } else { format!("netcoreapp{v}") }
            } else if s.starts_with(".NETStandard") {
                format!("netstandard{v}")
            } else if s.starts_with(".NETFramework") {
                format!("net{}", v.replace('.', ""))
            } else {
                "net10.0".into()
            }
        }
        _ => {
            let r = m.ensamblados_ref();
            let v = r.iter().find(|x| x.0 == "System.Runtime" || x.0 == "System.Private.CoreLib").map(|x| x.1.split('.').next().unwrap_or("").to_string());
            match v.and_then(|x| x.parse::<u32>().ok()) {
                Some(n @ 5..=99) => format!("net{n}.0"),
                _ if r.iter().any(|x| x.0 == "netstandard") => "netstandard2.0".into(),
                _ if r.iter().any(|x| x.0 == "mscorlib") => "net48".into(),
                _ => "net10.0".into(),
            }
        }
    };
    let tipo = if m.pe.es_dll && me.punto_entrada == 0 { "Library" } else if m.pe.subsistema == 2 { "WinExe" } else { "Exe" };
    let nulos = m.tiene_attr(t::MODULE, 1, "NullablePublicOnlyAttribute") || (1..=m.n_tipos()).any(|d| m.tiene_attr(t::TYPEDEF, d, "NullableContextAttribute"));
    let xml = |s: &str| s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;");
    let mut o = String::from("<Project Sdk=\"Microsoft.NET.Sdk\">\n\n  <PropertyGroup>\n");
    let mut p = |k: &str, v: &str| o.push_str(&format!("    <{k}>{}</{k}>\n", xml(v)));
    p("OutputType", tipo);
    p("TargetFramework", &marco);
    if !asm.is_empty() {
        p("AssemblyName", asm);
    }
    p("LangVersion", "latest");
    p("Nullable", if nulos { "annotations" } else { "disable" });
    p("ImplicitUsings", "disable");
    p("GenerateAssemblyInfo", "false");
    if inseguro {
        p("AllowUnsafeBlocks", "true");
    }
    o.push_str("  </PropertyGroup>\n");
    let base = |n: &str| api().por_ns.is_empty() || n == "mscorlib" || n == "netstandard" || n == "System" || n.starts_with("System.") || n == "Microsoft.CSharp" || n == "Microsoft.Win32.Primitives" || n == "Microsoft.Win32.Registry" || n.starts_with("Microsoft.VisualBasic") || n == "WindowsBase";
    let mut refs: Vec<_> = m.ensamblados_ref().into_iter().filter(|r| !base(&r.0)).collect();
    refs.sort();
    refs.dedup();
    if refs.iter().any(|r| r.0.starts_with("Microsoft.AspNetCore")) {
        o.push_str("\n  <ItemGroup>\n    <FrameworkReference Include=\"Microsoft.AspNetCore.App\" />\n  </ItemGroup>\n");
        refs.retain(|r| !r.0.starts_with("Microsoft.AspNetCore") && !r.0.starts_with("Microsoft.Extensions"));
    }
    if !refs.is_empty() {
        o.push_str("\n  <ItemGroup>\n");
        for (n, v) in &refs {
            o.push_str(&format!("    <Reference Include=\"{}, Version={v}\" />\n", xml(n)));
        }
        o.push_str("  </ItemGroup>\n");
        notas.push(format!("dependencias que hay que aportar para recompilar: {}", refs.iter().map(|r| r.0.escape_debug().to_string()).collect::<Vec<_>>().join(", ")));
    }
    o.push_str("\n</Project>\n");
    o
}

pub fn generar(datos: &[u8]) -> Result<(Salida, Estadistica), String> {
    generar_con(datos, &Default::default()).map(|r| (r.0, r.1))
}

/// Con los nombres que ha puesto el usuario. Devuelve también los que no se pueden aplicar.
pub fn generar_con(datos: &[u8], nombres: &Pedidos) -> Result<(Salida, Estadistica, Rechazos), String> {
    let mut m = Modulo::abrir(datos)?;
    let mut cambiados = 0;
    if let Some(p) = crate::renombrar::plan(&m, origen(&m)) {
        cambiados = p.cuantos;
        m = Modulo::abrir_con(datos, Some(p))?;
    }
    let ids = crate::relaciones::identidades(&m);
    let mut rechazos = vec![];
    if !nombres.is_empty() {
        let (p, no) = crate::renombrar::pedido(&m, &ids, nombres, Some(&m.meta.nuevos));
        rechazos = no;
        m = Modulo::abrir_con(datos, Some(p))?;
    }
    let n = Nombres::nuevo(&m);
    // DebuggableAttribute con optimizaciones desactivadas.
    let depuracion = m.attr(t::ASSEMBLY, 1, "DebuggableAttribute").is_some_and(|a| match a.fijos.as_slice() {
        [ValorAttr::Entero(_, v)] => v & 0x100 != 0,
        [_, ValorAttr::Entero(_, v)] => *v != 0,
        _ => false,
    });
    let g = Global { m: &m, n: &n, depuracion, fuera: Default::default(), init_sueltos: Default::default(), lectura_rota: Default::default() };
    let esp = Espacios::nuevo(&m, &n);
    let mut notas: Vec<String> = Vec::new();
    if let Some(l) = origen(&m) {
        notas.push(format!("el ensamblado se compiló desde {l}; el resultado es C# equivalente, no el código de origen"));
        notas.extend(sin_equivalente(&m, l));
    }
    if cambiados > 0 {
        notas.push(format!("nombres ofuscados: {cambiados} eran ilegales en C# o estaban repetidos y se han sustituido por otros estables; el número de cada uno (`Clase12`, `Metodo34`, `campo5`…) es su fila en los metadatos"));
    }
    notas.extend(m.particularidades());
    let mut lista: Vec<u32> = (2..=m.n_tipos()).filter(|d| m.padre[*d as usize] == 0 && !tipo_oculto(&m, *d)).collect();
    if m.metodos_de(1).next().is_some() || m.campos_de(1).next().is_some() {
        lista.insert(0, 1);
    }
    let mut hechos: HashSet<u32> = lista.iter().copied().collect();
    let mut est = Estadistica { metodos: 0, fallidos: 0, gotos: 0, opacas: 0, colas: 0, sin_il: 0, recortados: 0 };
    let mut archivos: Vec<Archivo> = Vec::new();
    let mut abiertos: Vec<(u32, Arch, String, String)> = Vec::new();
    let mut rutas: HashSet<String> = HashSet::new();
    let mut inseguro = false;
    while !lista.is_empty() {
        let sal: Vec<(u32, Arch, crate::clases::Archivo)> = lista
            .par_iter()
            .map(|d| {
                let arch = Arch::default();
                let a = escribir(&g, &arch, *d);
                (*d, arch, a)
            })
            .collect();
        let mut nuevas: BTreeSet<u32> = BTreeSet::new();
        for (d, arch, mut a) in sal {
            est.metodos += a.est.metodos;
            est.fallidos += a.est.fallidos;
            est.gotos += a.est.gotos;
            est.opacas += a.est.opacas;
            est.colas += a.est.colas;
            est.sin_il += a.est.sin_il;
            est.recortados += a.est.recortados;
            inseguro |= a.inseguro;
            notas.append(&mut a.notas);
            nuevas.extend(a.refs.iter().filter(|r| !hechos.contains(r)));
            let x = m.nom_def(d);
            let mut ruta = String::new();
            for p in x.ns.split('.').filter(|p| !p.is_empty()) {
                ruta.push_str(&recortar(&sanear(p)));
                ruta.push('/');
            }
            ruta.push_str(&recortar(&n.tipo[d as usize]));
            if x.aridad() > 0 {
                ruta.push_str(&format!("_{}", x.aridad()));
            }
            let mut r = format!("{ruta}.cs");
            let mut k = 1;
            while !rutas.insert(r.to_lowercase()) {
                k += 1;
                r = format!("{ruta}_{k}.cs");
            }
            abiertos.push((d, arch, r, std::mem::take(&mut a.texto)));
        }
        lista = nuevas.into_iter().collect();
        hechos.extend(&lista);
    }
    if est.colas > 0 {
        notas.push(format!("{} llamadas finales (`tail.`) escritas como llamadas corrientes: C# no tiene esa forma y una recursión muy honda puede agotar la pila", est.colas));
    }
    if est.opacas > 0 {
        notas.push(format!("condiciones que siempre valen lo mismo: {}, retiradas con el código inalcanzable que guardaban (basura de un ofuscador o restos del compilador)", est.opacas));
    }
    if est.sin_il > 0 {
        let ocultos = (1..=m.meta.filas(t::METHOD)).filter(|f| m.sin_il(*f)).count().saturating_sub(est.sin_il);
        let mas = if ocultos > 0 { format!("; otros {ocultos}, generados por el compilador (lambdas, máquinas de estados, accesores), no se muestran") } else { String::new() };
        notas.push(format!("{} de {} métodos sin cuerpo: el IL se retiró del ensamblado (compilación anticipada o recorte) y solo queda su firma{mas}", est.sin_il, est.metodos));
    }
    if est.recortados > 0 {
        notas.push(format!("ensamblado recortado (trimming): {} métodos sustituidos por `throw new NotSupportedException(\"Linked away\")`", est.recortados));
    }
    let fuera = g.fuera.lock().unwrap_or_else(|e| e.into_inner()).clone();
    let sueltas = init_sueltos(&m, &g.init_sueltos.lock().unwrap_or_else(|e| e.into_inner()));
    let rotas: BTreeSet<u32> = g.lectura_rota.lock().unwrap_or_else(|e| e.into_inner()).iter().filter(|x| x.0 == 0 || sueltas.contains(&x.0)).map(|x| x.1).collect();
    if !sueltas.is_empty() {
        let v: Vec<String> = sueltas.iter().map(|p| m.meta.texto(t::PROPERTY, *p, 1).escape_debug().to_string()).collect::<BTreeSet<_>>().into_iter().collect();
        notas.push(format!("propiedades `init` declaradas `set`, porque el código las asigna donde C# no lo admite: {}", v.join(", ")));
    }
    let de_archivo: HashMap<String, u32> = abiertos.iter().map(|x| (x.2.clone(), x.0)).collect();
    archivos.par_extend(abiertos.into_par_iter().map(|(d, arch, ruta, texto)| {
        let s = cerrar(&esp, &n, &arch, &texto, &m.nom_def(d).ns, &tapados(&m, &n, d), false);
        Archivo { ruta, texto: resolver_modos(resolver_init(s, &sueltas, &rotas), &fuera) }
    }));
    let arch = Arch::default();
    let (s, ns) = ensamblado(&g, &arch);
    notas.extend(ns);
    if !s.is_empty() {
        let s = cerrar(&esp, &n, &arch, &s, "", &HashMap::new(), false);
        archivos.push(Archivo { ruta: "Properties/AssemblyInfo.cs".into(), texto: s });
    }
    for f in 1..=m.meta.filas(t::MANIFESTRESOURCE) {
        notas.push(format!("recurso incrustado no exportado: {}", m.meta.texto(t::MANIFESTRESOURCE, f, 2).escape_debug()));
    }
    let p = csproj(&m, inseguro, &mut notas);
    let asm = sanear_archivo(m.meta.texto(t::ASSEMBLY, 1, 7));
    archivos.push(Archivo { ruta: format!("{asm}.csproj"), texto: p });
    let (mut grafo, buscados) = crate::relaciones::grafo(&m, &n, &ids);
    crate::relaciones::situar(&mut grafo, &archivos, &buscados, &de_archivo);
    Ok((Salida { lenguaje: "C#", archivos, notas, grafo }, est, rechazos))
}

/// Las propiedades que se redefinen o implementan entre sí llevan el mismo accesor.
fn init_sueltos(m: &Modulo, v: &HashSet<u32>) -> BTreeSet<u32> {
    if v.is_empty() {
        return BTreeSet::new();
    }
    let corto = |p: u32| {
        let n = m.meta.texto(t::PROPERTY, p, 1);
        n.rsplit('.').next().unwrap_or(n)
    };
    let nombres: HashSet<&str> = v.iter().map(|p| corto(*p)).collect();
    let virtual_ = |p: u32| m.semantica.get(&(t::PROPERTY, p)).into_iter().flatten().any(|a| m.meta.celda(t::METHOD, a.1, 2) & 0x40 != 0);
    let familia = v.iter().any(|p| virtual_(*p));
    (1..=m.meta.filas(t::PROPERTY)).filter(|p| v.contains(p) || familia && virtual_(*p) && nombres.contains(corto(*p))).collect()
}

/// Escribe los accesores que dejó pendientes `marca_init` y los `readonly` de los campos.
fn resolver_init(s: String, sueltas: &BTreeSet<u32>, rotas: &BTreeSet<u32>) -> String {
    if !s.contains('\u{6}') {
        return s;
    }
    let mut o = String::with_capacity(s.len());
    let mut resto = &s[..];
    while let Some(i) = resto.find('\u{6}') {
        o.push_str(&resto[..i]);
        let Some(j) = resto[i..].find('\u{7}') else { break };
        let n = &resto[i + 1..i + j];
        o.push_str(match n.strip_prefix('c') {
            // Campo de solo lectura.
            Some(c) if c.parse().is_ok_and(|c: u32| rotas.contains(&c)) => "",
            Some(_) => "readonly ",
            None if n.parse().is_ok_and(|p: u32| sueltas.contains(&p)) => "set",
            None => "init",
        });
        resto = &resto[i + j + 1..];
    }
    o.push_str(resto);
    o
}

/// Decide `ref` u `out` en los argumentos de métodos cuya definición no está.
fn resolver_modos(s: String, fuera: &HashSet<String>) -> String {
    if !s.contains('\u{3}') {
        return s;
    }
    let mut o = String::with_capacity(s.len());
    let mut r = s.as_str();
    while let Some(i) = r.find('\u{3}') {
        o.push_str(&r[..i]);
        let Some(j) = r[i..].find('\u{4}') else { break };
        let clave = &r[i + 1..i + j];
        r = &r[i + j + 1..];
        if let (true, Some(x)) = (fuera.contains(clave), r.strip_prefix("ref ")) {
            o.push_str("out ");
            r = x;
        }
    }
    o.push_str(r);
    o
}

fn recortar(s: &str) -> String {
    s.chars().take(120).collect()
}
fn sanear_archivo(s: &str) -> String {
    let r: String = s.chars().take(120).map(|c| if c.is_alphanumeric() || matches!(c, '.' | '_' | '-') { c } else { '_' }).collect();
    let r = r.trim_matches('.').to_string();
    if r.is_empty() { "proyecto".into() } else { r }
}
