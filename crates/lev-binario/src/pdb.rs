//! PDB de Microsoft con `pdb2`. El lector es único, así que los módulos se recorren en serie.

use crate::depuracion::*;
use pdb2::{AddressMap, FallibleIterator, ItemFinder, PrimitiveKind as P, SymbolData, TypeData, TypeIndex, Variant};
use rustc_hash::FxHashMap;
use std::io::Cursor;

pub struct Leido {
    pub dep: Depuracion,
    /// Símbolos públicos: (nombre decorado, RVA, es función).
    pub publicos: Vec<(String, u64, bool)>,
    pub guid: [u8; 16],
}

pub fn leer(b: &[u8], base: u64, ancho: u8) -> Result<Leido, String> {
    // El lector de terceros da por buenos algunos campos; un archivo dañado no debe tumbar el programa.
    std::panic::catch_unwind(|| interpretar(b, base, ancho).map_err(|e| format!("PDB ilegible: {e}"))).unwrap_or_else(|_| Err("PDB dañado".into()))
}

struct Tipos<'t> {
    buscador: ItemFinder<'t, TypeIndex>,
    ids: FxHashMap<u32, IdTipo>,
    tipos: Vec<Tipo>,
    pendientes: Vec<(TypeIndex, IdTipo)>,
    /// Definición completa de cada tipo que solo se cita por su declaración.
    completos: FxHashMap<String, TypeIndex>,
    ancho: u8,
}

fn interpretar(b: &[u8], base: u64, ancho: u8) -> pdb2::Result<Leido> {
    let mut pdb = pdb2::PDB::open(Cursor::new(b))?;
    let guid = *pdb.pdb_information()?.guid.as_bytes();
    let mapa = pdb.address_map()?;
    let info = pdb.type_information()?;
    let mut t = Tipos { buscador: info.finder(), ids: FxHashMap::default(), tipos: vec![], pendientes: vec![], completos: FxHashMap::default(), ancho };
    let mut it = info.iter();
    while let Some(x) = it.next()? {
        t.buscador.update(&it);
        let (nombre, props) = match x.parse() {
            Ok(TypeData::Class(c)) => (c.unique_name.unwrap_or(c.name), c.properties),
            Ok(TypeData::Union(c)) => (c.unique_name.unwrap_or(c.name), c.properties),
            Ok(TypeData::Enumeration(c)) => (c.unique_name.unwrap_or(c.name), c.properties),
            _ => continue,
        };
        if !props.forward_reference() {
            t.completos.insert(nombre.to_string().into_owned(), x.index());
        }
    }
    let mut dep = Depuracion { registros: Registros::CodeView, ..Default::default() };
    let mut publicos = vec![];
    let rva = |m: &AddressMap, o: pdb2::PdbInternalSectionOffset| o.to_rva(m).map(|r| base.wrapping_add(r.0.into()));
    let globales = pdb.global_symbols()?;
    let mut it = globales.iter();
    while let Some(s) = it.next()? {
        match s.parse() {
            Ok(SymbolData::Public(p)) => {
                if let Some(d) = rva(&mapa, p.offset) {
                    publicos.push((p.name.to_string().into_owned(), d, p.function || p.code));
                }
            }
            Ok(SymbolData::Data(v)) => global(&mut dep, &mut t, &v, rva(&mapa, v.offset)),
            _ => {}
        }
    }
    let textos = pdb.string_table().ok();
    let mut archivos: FxHashMap<String, u32> = FxHashMap::default();
    let dbi = pdb.debug_information()?;
    let mut modulos = dbi.modules()?;
    while let Some(m) = modulos.next()? {
        let Ok(Some(i)) = pdb.module_info(&m) else { continue };
        if modulo(&i, &mapa, &rva, &mut dep, &mut t).is_err() {
            dep.notas.push(format!("PDB: módulo {} incompleto", m.module_name()));
        }
        let (Some(textos), Ok(prog)) = (&textos, i.line_program()) else { continue };
        let mut filas = prog.lines();
        while let Ok(Some(l)) = filas.next() {
            let Some(dir) = rva(&mapa, l.offset) else { continue };
            let nombre = prog.get_file_info(l.file_index).ok().and_then(|f| f.name.to_string_lossy(textos).ok()).map_or("?".into(), |n| n.into_owned());
            let archivo = *archivos.entry(nombre).or_insert_with_key(|n| {
                dep.archivos.push(n.clone());
                dep.archivos.len() as u32 - 1
            });
            dep.lineas.push(Linea { dir, fin: false, archivo, linea: l.line_start, columna: l.column_start.unwrap_or(0) });
        }
    }
    t.resolver();
    dep.tipos = t.tipos;
    dep.funciones.sort_by(|a, b| (a.dir, &a.nombre).cmp(&(b.dir, &b.nombre)));
    dep.funciones.dedup_by_key(|f| f.dir);
    dep.lineas.sort();
    dep.lineas.dedup();
    Ok(Leido { dep, publicos, guid })
}

fn global(dep: &mut Depuracion, t: &mut Tipos, v: &pdb2::DataSymbol, dir: Option<u64>) {
    if let Some(d) = dir {
        let tipo = t.id(v.type_index);
        dep.globales.push(Variable { nombre: v.name.to_string().into_owned(), tipo, ubicacion: Ubicacion::Direccion(d) });
    }
}

fn modulo(i: &pdb2::ModuleInfo, mapa: &AddressMap, rva: &dyn Fn(&AddressMap, pdb2::PdbInternalSectionOffset) -> Option<u64>, dep: &mut Depuracion, t: &mut Tipos) -> pdb2::Result<()> {
    let mut it = i.symbols()?;
    let mut actual: Option<FuncionDep> = None;
    let mut nivel = 0u32;
    // Las funciones incrustadas traen sus propias variables, que no son de esta.
    let mut incrustadas = 0u32;
    let mut quedan = 0usize;
    let mut destino: Option<(bool, usize)> = None;
    while let Some(s) = it.next()? {
        let Ok(d) = s.parse() else { continue };
        match d {
            SymbolData::Procedure(p) => {
                let Some(dir) = rva(mapa, p.offset) else { continue };
                let mut f = FuncionDep { nombre: p.name.to_string().into_owned(), dir, fin: dir.saturating_add(p.len.into()), no_retorna: p.flags.never, ..Default::default() };
                quedan = usize::MAX;
                if let Some((ret, n, var)) = t.firma(p.type_index) {
                    f.retorno = ret;
                    f.variadica = var;
                    quedan = n;
                }
                actual = Some(f);
                (nivel, incrustadas) = (0, 0);
            }
            SymbolData::Block(_) => nivel += 1,
            SymbolData::InlineSite(_) => incrustadas += 1,
            SymbolData::InlineSiteEnd => incrustadas = incrustadas.saturating_sub(1),
            SymbolData::ScopeEnd | SymbolData::ProcedureEnd => {
                if nivel > 0 {
                    nivel -= 1;
                } else if let Some(f) = actual.take() {
                    dep.funciones.push(f);
                }
            }
            SymbolData::Data(v) if actual.is_none() => global(dep, t, &v, rva(mapa, v.offset)),
            _ => {
                let Some(f) = actual.as_mut().filter(|_| incrustadas == 0) else { continue };
                let mut nueva = |param: Option<bool>, nombre: String, tipo, u: Ubicacion| {
                    // Los símbolos antiguos no marcan los parámetros: son los primeros, tantos como dice el tipo.
                    let es = param.unwrap_or(f.parametros.len() < quedan && quedan != usize::MAX && f.locales.is_empty());
                    let v = if es { &mut f.parametros } else { &mut f.locales };
                    v.push(Variable { nombre, tipo, ubicacion: u });
                    (es, v.len() - 1)
                };
                match d {
                    SymbolData::Local(l) => {
                        let tipo = t.id(l.type_index);
                        destino = Some(nueva(Some(l.flags.isparam), l.name.to_string().into_owned(), tipo, Ubicacion::Ninguna));
                    }
                    SymbolData::RegisterRelative(r) => {
                        let tipo = t.id(r.type_index);
                        nueva(None, r.name.to_string().into_owned(), tipo, Ubicacion::EnRegistro(r.register.0, r.offset.into()));
                    }
                    SymbolData::BasePointerRelative(r) => {
                        let tipo = t.id(r.type_index);
                        nueva(None, r.name.to_string().into_owned(), tipo, Ubicacion::Marco(r.offset.into()));
                    }
                    SymbolData::RegisterVariable(r) => {
                        let tipo = t.id(r.type_index);
                        nueva(None, r.name.to_string().into_owned(), tipo, Ubicacion::Registro(r.register.0));
                    }
                    SymbolData::DefRangeRegister(r) => tramo(f, destino, rva(mapa, r.range.offset), r.range.cb_range, Ubicacion::Registro(r.register.0)),
                    SymbolData::DefRangeRegisterRelative(r) => {
                        tramo(f, destino, rva(mapa, r.range.offset), r.range.cb_range, Ubicacion::EnRegistro(r.base_register.0, r.offset_base_pointer.into()));
                    }
                    SymbolData::DefRangeFramePointerRelative(r) => tramo(f, destino, rva(mapa, r.range.offset), r.range.cb_range, Ubicacion::Marco(r.offset.into())),
                    SymbolData::DefRangeFramePointerRelativeFullScope(r) => {
                        let (a, z) = (f.dir, f.fin);
                        tramo(f, destino, Some(a), (z - a).min(u16::MAX.into()) as u16, Ubicacion::Marco(r.offset.into()));
                    }
                    _ => {}
                }
            }
        }
    }
    Ok(())
}

fn tramo(f: &mut FuncionDep, destino: Option<(bool, usize)>, dir: Option<u64>, largo: u16, u: Ubicacion) {
    let (Some((par, i)), Some(d)) = (destino, dir) else { return };
    let Some(v) = (if par { f.parametros.get_mut(i) } else { f.locales.get_mut(i) }) else { return };
    let t = (d, d + u64::from(largo), u);
    match &mut v.ubicacion {
        Ubicacion::Tramos(l) => l.push(t),
        otra => *otra = Ubicacion::Tramos(vec![t]),
    }
}

impl Tipos<'_> {
    fn id(&mut self, i: TypeIndex) -> Option<IdTipo> {
        // T_NOTYPE y T_VOID.
        if matches!(i.0, 0 | 3) {
            return None;
        }
        if let Some(x) = self.ids.get(&i.0) {
            return Some(*x);
        }
        let n = self.tipos.len() as u32;
        self.tipos.push(Tipo::Desconocido);
        self.ids.insert(i.0, n);
        self.pendientes.push((i, n));
        Some(n)
    }

    fn firma(&mut self, i: TypeIndex) -> Option<(Option<IdTipo>, usize, bool)> {
        let (ret, args, este) = match self.buscador.find(i).ok()?.parse().ok()? {
            TypeData::Procedure(p) => (p.return_type?, p.argument_list, 0),
            TypeData::MemberFunction(p) => (p.return_type, p.argument_list, usize::from(p.this_pointer_type.is_some())),
            _ => return None,
        };
        let a = self.argumentos(args);
        let variadica = a.last() == Some(&TypeIndex(0));
        Some((self.id(ret), a.len() + este - usize::from(variadica), variadica))
    }

    fn argumentos(&self, i: TypeIndex) -> Vec<TypeIndex> {
        match self.buscador.find(i).and_then(|t| t.parse()) {
            Ok(TypeData::ArgumentList(l)) => l.arguments,
            _ => vec![],
        }
    }

    fn resolver(&mut self) {
        while let Some((i, n)) = self.pendientes.pop() {
            if let Some(t) = self.traducir(i) {
                self.tipos[n as usize] = t;
            }
        }
    }

    fn campos(&self, i: Option<TypeIndex>) -> Vec<TypeData<'_>> {
        let (mut v, mut sig) = (vec![], i);
        for _ in 0..1024 {
            let Some(i) = sig else { break };
            let Ok(TypeData::FieldList(l)) = self.buscador.find(i).and_then(|t| t.parse()) else { break };
            v.extend(l.fields);
            sig = l.continuation;
        }
        v
    }

    fn miembros(&mut self, i: Option<TypeIndex>) -> Vec<Miembro> {
        let lista: Vec<(String, TypeIndex, u64, bool)> = self
            .campos(i)
            .iter()
            .filter_map(|c| match c {
                TypeData::Member(m) => Some((m.name.to_string().into_owned(), m.field_type, m.offset, false)),
                TypeData::BaseClass(b) => Some((String::new(), b.base_class, b.offset.into(), true)),
                _ => None,
            })
            .collect();
        lista
            .into_iter()
            .map(|(nombre, t, desp, base)| {
                let (t, bits) = match self.buscador.find(t).and_then(|t| t.parse()) {
                    Ok(TypeData::Bitfield(b)) => (b.underlying_type, Some((b.position.into(), b.length.into()))),
                    _ => (t, None),
                };
                Miembro { nombre, tipo: self.id(t), desp, bits, base }
            })
            .collect()
    }

    fn traducir(&mut self, i: TypeIndex) -> Option<Tipo> {
        let t = self.buscador.find(i).ok()?.parse().ok()?;
        let completo = |s: &Self, n: String| s.completos.get(&n).copied().filter(|x| *x != i);
        let nombre = |n: pdb2::RawString| {
            let n = n.to_string().into_owned();
            if n.starts_with("<unnamed") || n.starts_with("<anonymous") { String::new() } else { n }
        };
        Some(match t {
            TypeData::Primitive(p) => {
                let b = primitivo(p.kind);
                if p.indirection.is_some() {
                    // El tipo apuntado es el mismo índice sin los bits de indirección.
                    Tipo::Puntero(self.id(TypeIndex(i.0 & 0xff)))
                } else {
                    b
                }
            }
            TypeData::Pointer(p) => {
                let x = self.id(p.underlying_type);
                let base = if p.attributes.is_reference() { Tipo::Referencia(x) } else { Tipo::Puntero(x) };
                if p.attributes.is_const() {
                    self.tipos.push(base);
                    Tipo::Constante(Some(self.tipos.len() as u32 - 1))
                } else {
                    base
                }
            }
            TypeData::Modifier(m) => {
                let x = self.id(m.underlying_type);
                match (m.constant, m.volatile) {
                    (true, _) => Tipo::Constante(x),
                    (_, true) => Tipo::Volatil(x),
                    _ => Tipo::Alias { nombre: String::new(), tipo: x },
                }
            }
            TypeData::Class(c) => {
                if c.properties.forward_reference()
                    && let Some(d) = completo(self, c.unique_name.unwrap_or(c.name).to_string().into_owned())
                {
                    return self.traducir(d);
                }
                let clase = if c.kind == pdb2::ClassKind::Struct { ClaseAgregado::Estructura } else { ClaseAgregado::Clase };
                Tipo::Agregado { clase, nombre: nombre(c.name), tam: c.size, miembros: self.miembros(c.fields), declaracion: c.properties.forward_reference() }
            }
            TypeData::Union(c) => {
                if c.properties.forward_reference()
                    && let Some(d) = completo(self, c.unique_name.unwrap_or(c.name).to_string().into_owned())
                {
                    return self.traducir(d);
                }
                Tipo::Agregado { clase: ClaseAgregado::Union, nombre: nombre(c.name), tam: c.size, miembros: self.miembros(Some(c.fields)), declaracion: c.properties.forward_reference() }
            }
            TypeData::Enumeration(e) => {
                if e.properties.forward_reference()
                    && let Some(d) = completo(self, e.unique_name.unwrap_or(e.name).to_string().into_owned())
                {
                    return self.traducir(d);
                }
                let valores = self
                    .campos(Some(e.fields))
                    .iter()
                    .filter_map(|c| match c {
                        TypeData::Enumerate(v) => Some((v.name.to_string().into_owned(), valor(v.value))),
                        _ => None,
                    })
                    .collect();
                let tam = match self.buscador.find(e.underlying_type).and_then(|t| t.parse()) {
                    Ok(TypeData::Primitive(p)) => match primitivo(p.kind) {
                        Tipo::Base { tam, .. } => tam,
                        _ => 4,
                    },
                    _ => 4,
                };
                Tipo::Enumeracion { nombre: nombre(e.name), tam, valores }
            }
            TypeData::Array(a) => {
                // Las dimensiones vienen en bytes acumulados: cada una se divide por el tamaño de la anterior.
                let mut previo = self.tam(a.element_type, 0).unwrap_or(0);
                let mut dims: Vec<Option<u64>> = vec![];
                for d in &a.dimensions {
                    dims.push(u64::from(*d).checked_div(previo));
                    previo = (*d).into();
                }
                dims.reverse();
                Tipo::Arreglo { elemento: self.id(a.element_type), dimensiones: dims }
            }
            TypeData::Procedure(p) => self.funcion(p.return_type, None, p.argument_list),
            TypeData::MemberFunction(p) => self.funcion(Some(p.return_type), p.this_pointer_type, p.argument_list),
            TypeData::Bitfield(b) => Tipo::Alias { nombre: String::new(), tipo: self.id(b.underlying_type) },
            _ => return None,
        })
    }

    fn funcion(&mut self, r: Option<TypeIndex>, este: Option<TypeIndex>, args: TypeIndex) -> Tipo {
        let mut a = self.argumentos(args);
        let variadica = a.last() == Some(&TypeIndex(0));
        if variadica {
            a.pop();
        }
        let parametros = este.into_iter().chain(a).map(|x| self.id(x)).collect();
        Tipo::Funcion { retorno: r.and_then(|r| self.id(r)), parametros, variadica }
    }

    fn tam(&self, i: TypeIndex, nivel: u32) -> Option<u64> {
        if nivel > 16 {
            return None;
        }
        match self.buscador.find(i).ok()?.parse().ok()? {
            TypeData::Primitive(p) if p.indirection.is_some() => Some(self.ancho.into()),
            TypeData::Primitive(p) => match primitivo(p.kind) {
                Tipo::Base { tam, .. } => Some(tam),
                _ => None,
            },
            TypeData::Pointer(p) => Some(p.attributes.size().into()),
            TypeData::Modifier(m) => self.tam(m.underlying_type, nivel + 1),
            TypeData::Class(c) if c.properties.forward_reference() => {
                let d = self.completos.get(&*c.unique_name.unwrap_or(c.name).to_string())?;
                self.tam(*d, nivel + 1)
            }
            TypeData::Union(c) if c.properties.forward_reference() => {
                let d = self.completos.get(&*c.unique_name.unwrap_or(c.name).to_string())?;
                self.tam(*d, nivel + 1)
            }
            TypeData::Class(c) => Some(c.size),
            TypeData::Union(c) => Some(c.size),
            TypeData::Enumeration(e) => self.tam(e.underlying_type, nivel + 1),
            TypeData::Array(a) => a.dimensions.last().map(|d| (*d).into()),
            _ => None,
        }
    }
}

fn valor(v: Variant) -> i64 {
    match v {
        Variant::U8(x) => x.into(),
        Variant::U16(x) => x.into(),
        Variant::U32(x) => x.into(),
        Variant::U64(x) => x as i64,
        Variant::I8(x) => x.into(),
        Variant::I16(x) => x.into(),
        Variant::I32(x) => x.into(),
        Variant::I64(x) => x,
    }
}

fn primitivo(p: P) -> Tipo {
    use Codificacion::*;
    let (nombre, tam, codificacion) = match p {
        P::NoType => return Tipo::Desconocido,
        P::Void => return Tipo::Vacio,
        P::Char | P::RChar => ("char", 1, Caracter),
        P::UChar => ("unsigned char", 1, Natural),
        P::WChar => ("wchar_t", 2, Caracter),
        P::RChar16 => ("char16_t", 2, Caracter),
        P::RChar32 => ("char32_t", 4, Caracter),
        P::Char8 => ("char8_t", 1, Caracter),
        P::I8 => ("int8_t", 1, Entero),
        P::U8 => ("uint8_t", 1, Natural),
        P::Short | P::I16 => ("short", 2, Entero),
        P::UShort | P::U16 => ("unsigned short", 2, Natural),
        P::Long => ("long", 4, Entero),
        P::ULong => ("unsigned long", 4, Natural),
        P::I32 => ("int", 4, Entero),
        P::U32 => ("unsigned int", 4, Natural),
        P::Quad | P::I64 => ("long long", 8, Entero),
        P::UQuad | P::U64 => ("unsigned long long", 8, Natural),
        P::Octa | P::I128 => ("__int128", 16, Entero),
        P::UOcta | P::U128 => ("unsigned __int128", 16, Natural),
        P::F16 => ("_Float16", 2, Flotante),
        P::F32 | P::F32PP => ("float", 4, Flotante),
        P::F64 => ("double", 8, Flotante),
        P::F80 => ("long double", 10, Flotante),
        P::Bool8 => ("bool", 1, Booleano),
        P::Bool16 => ("bool16", 2, Booleano),
        P::Bool32 => ("bool32", 4, Booleano),
        P::Bool64 => ("bool64", 8, Booleano),
        P::HRESULT => ("HRESULT", 4, Entero),
        _ => return Tipo::Base { nombre: format!("{p:?}"), tam: 0, codificacion: Otra },
    };
    Tipo::Base { nombre: nombre.into(), tam, codificacion }
}
