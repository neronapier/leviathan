//! DWARF 2 a 5 con `gimli`. Las unidades se leen en paralelo y se juntan en orden.

use crate::depuracion::*;
use gimli::{AttributeValue as V, DebuggingInformationEntry, Dwarf, EndianSlice, Expression, Operation, Reader, RunTimeEndian, Unit, UnitOffset, constants as k};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::borrow::Cow;

type R<'a> = EndianSlice<'a, RunTimeEndian>;
type Die<'a> = DebuggingInformationEntry<R<'a>>;

#[derive(Default)]
struct Parte {
    tipos: Vec<Tipo>,
    /// Posición en `.debug_info` de cada tipo, para las referencias entre unidades.
    lugares: Vec<(usize, IdTipo)>,
    /// Tipos que son una referencia a otra unidad.
    ajenos: Vec<(IdTipo, usize)>,
    funciones: Vec<FuncionDep>,
    globales: Vec<Variable>,
    archivos: Vec<String>,
    lineas: Vec<Linea>,
    notas: Vec<String>,
}

#[derive(Clone, Default)]
struct Decl {
    nombre: Option<String>,
    enlace: Option<String>,
    tipo: Option<IdTipo>,
    /// `specification` o `abstract_origin`.
    de: Option<usize>,
    no_retorna: bool,
    linea: u32,
    archivo: Option<u32>,
}

#[derive(Clone)]
enum Marco {
    Nada,
    Omitir,
    Espacio(String),
    Agregado(IdTipo, String),
    Enumeracion(IdTipo),
    Arreglo(IdTipo),
    TipoFuncion(IdTipo),
    /// Índice en `Parte::funciones`.
    Funcion(usize),
}

pub fn leer(secs: &FxHashMap<&'static str, Cow<[u8]>>, mayor: bool) -> Option<Depuracion> {
    if secs.get("debug_info").is_none_or(|s| s.is_empty()) {
        return None;
    }
    let orden = if mayor { RunTimeEndian::Big } else { RunTimeEndian::Little };
    let dw = Dwarf::load(|id| {
        let d = secs.get(id.name().trim_start_matches('.')).map_or(&[][..], |d| &d[..]);
        Ok::<_, ()>(EndianSlice::new(d, orden))
    })
    .ok()?;
    let mut notas = vec![];
    let mut cabeceras = vec![];
    let mut it = dw.units();
    loop {
        match it.next() {
            Ok(Some(h)) => cabeceras.push(h),
            Ok(None) => break,
            Err(e) => {
                notas.push(format!("DWARF: cabecera de unidad ilegible ({e})"));
                break;
            }
        }
    }
    let partes: Vec<Parte> = cabeceras
        .into_par_iter()
        .map(|h| {
            let mut p = Parte::default();
            match dw.unit(h) {
                Ok(u) => {
                    let mut l = Lector { dw: &dw, u: &u, p: &mut p, ids: FxHashMap::default(), decls: FxHashMap::default(), origen: vec![], archivos: FxHashMap::default() };
                    if let Err(e) = l.lineas() {
                        l.p.notas.push(format!("DWARF: tabla de líneas incompleta ({e})"));
                    }
                    if let Err(e) = l.entradas() {
                        l.p.notas.push(format!("DWARF: unidad incompleta ({e})"));
                    }
                    l.cerrar();
                    if u.dwo_id.is_some() && p.funciones.is_empty() {
                        p.notas.push("DWARF dividido: los archivos .dwo no se leen".into());
                    }
                }
                Err(e) => p.notas.push(format!("DWARF: unidad ilegible ({e})")),
            }
            p
        })
        .collect();

    let mut d = Depuracion { notas, ..Default::default() };
    let mut lugares: FxHashMap<usize, IdTipo> = FxHashMap::default();
    let mut ajenos = vec![];
    let mut archivos: FxHashMap<String, u32> = FxHashMap::default();
    for p in partes {
        let base = d.tipos.len() as u32;
        lugares.extend(p.lugares.into_iter().map(|(l, t)| (l, t + base)));
        ajenos.extend(p.ajenos.into_iter().map(|(t, l)| (t + base, l)));
        let mapa: Vec<u32> = p
            .archivos
            .into_iter()
            .map(|a| {
                *archivos.entry(a).or_insert_with_key(|a| {
                    d.archivos.push(a.clone());
                    d.archivos.len() as u32 - 1
                })
            })
            .collect();
        let mas = |t: &mut Option<IdTipo>| {
            if let Some(t) = t {
                *t += base;
            }
        };
        d.tipos.extend(p.tipos.into_iter().map(|mut t| {
            match &mut t {
                Tipo::Puntero(x) | Tipo::Referencia(x) | Tipo::Constante(x) | Tipo::Volatil(x) | Tipo::Alias { tipo: x, .. } | Tipo::Arreglo { elemento: x, .. } => mas(x),
                Tipo::Agregado { miembros, .. } => miembros.iter_mut().for_each(|m| mas(&mut m.tipo)),
                Tipo::Funcion { retorno, parametros, .. } => {
                    mas(retorno);
                    parametros.iter_mut().for_each(mas);
                }
                _ => {}
            }
            t
        }));
        d.funciones.extend(p.funciones.into_iter().map(|mut f| {
            mas(&mut f.retorno);
            f.parametros.iter_mut().chain(&mut f.locales).for_each(|v| mas(&mut v.tipo));
            f.archivo = f.archivo.and_then(|a| mapa.get(a as usize).copied());
            f
        }));
        d.globales.extend(p.globales.into_iter().map(|mut v| {
            mas(&mut v.tipo);
            v
        }));
        d.lineas.extend(p.lineas.into_iter().filter_map(|l| Some(Linea { archivo: *mapa.get(l.archivo as usize)?, ..l })));
        for n in p.notas {
            if d.notas.len() < 50 && !d.notas.contains(&n) {
                d.notas.push(n);
            }
        }
    }
    // Una referencia a otra unidad se convierte en alias sin nombre propio del tipo citado.
    for (t, l) in ajenos {
        if let Some(x) = lugares.get(&l).copied().filter(|x| *x != t) {
            let nombre = nombre_tipo(&d.tipos[x as usize]);
            d.tipos[t as usize] = Tipo::Alias { nombre, tipo: Some(x) };
        }
    }
    d.funciones.par_sort_by(|a, b| (a.dir, a.fin, &a.nombre).cmp(&(b.dir, b.fin, &b.nombre)));
    d.funciones.dedup_by(|a, b| a.dir == b.dir && a.nombre == b.nombre);
    d.lineas.par_sort();
    d.lineas.dedup();
    // En una misma dirección, el final de una secuencia no debe ocultar el principio de la siguiente.
    let mut i = 0;
    d.lineas.retain({
        let copia: Vec<(u64, bool)> = d.lineas.iter().map(|l| (l.dir, l.fin)).collect();
        move |l| {
            let j = i;
            i += 1;
            !(l.fin && j > 0 && copia[j - 1] == (l.dir, false))
        }
    });
    Some(d)
}

fn nombre_tipo(t: &Tipo) -> String {
    match t {
        Tipo::Base { nombre, .. } | Tipo::Agregado { nombre, .. } | Tipo::Enumeracion { nombre, .. } | Tipo::Alias { nombre, .. } => nombre.clone(),
        _ => String::new(),
    }
}

struct Lector<'a, 'p> {
    dw: &'p Dwarf<R<'a>>,
    u: &'p Unit<R<'a>>,
    p: &'p mut Parte,
    ids: FxHashMap<usize, IdTipo>,
    decls: FxHashMap<usize, Decl>,
    /// DIE de cada función y de sus variables, para completar los nombres heredados al final.
    origen: Vec<(usize, Vec<usize>, Vec<usize>)>,
    archivos: FxHashMap<u64, u32>,
}

impl<'a> Lector<'a, '_> {
    fn texto(&self, v: V<R<'a>>) -> Option<String> {
        self.dw.attr_string(self.u, v).ok().map(|s| s.to_string_lossy().into_owned())
    }

    fn nombre(&self, d: &Die<'a>) -> Option<String> {
        d.attr_value(k::DW_AT_name).and_then(|v| self.texto(v))
    }

    fn numero(d: &Die<'a>, a: gimli::DwAt) -> Option<u64> {
        match d.attr_value(a)? {
            V::Sdata(v) => Some(v as u64),
            v => v.udata_value(),
        }
    }

    fn id(&mut self, lugar: usize) -> IdTipo {
        if let Some(i) = self.ids.get(&lugar) {
            return *i;
        }
        let i = self.p.tipos.len() as u32;
        self.p.tipos.push(Tipo::Desconocido);
        self.ids.insert(lugar, i);
        i
    }

    fn tipo(&mut self, d: &Die<'a>, a: gimli::DwAt) -> Option<IdTipo> {
        match d.attr_value(a)? {
            V::UnitRef(UnitOffset(o)) => Some(self.id(o)),
            V::DebugInfoRef(o) => {
                if let Some(UnitOffset(o)) = o.to_unit_offset(&self.u.header) {
                    return Some(self.id(o));
                }
                // Clave imposible dentro de la unidad para no chocar con las propias.
                let i = self.id(usize::MAX - o.0);
                self.p.ajenos.push((i, o.0));
                Some(i)
            }
            _ => None,
        }
    }

    fn lineas(&mut self) -> gimli::Result<()> {
        let Some(prog) = self.u.line_program.clone() else { return Ok(()) };
        let mut filas = prog.rows();
        while let Some((cab, f)) = filas.next_row()? {
            let n = f.file_index();
            let archivo = match self.archivos.get(&n) {
                Some(a) => *a,
                None => {
                    let ruta = cab.file(n).map(|a| {
                        let nombre = self.texto(a.path_name()).unwrap_or_default();
                        let dir = a.directory(cab).and_then(|d| self.texto(d)).unwrap_or_default();
                        if nombre.starts_with('/') || dir.is_empty() { nombre } else { format!("{dir}/{nombre}") }
                    });
                    self.p.archivos.push(ruta.unwrap_or_else(|| "?".into()));
                    let a = self.p.archivos.len() as u32 - 1;
                    self.archivos.insert(n, a);
                    a
                }
            };
            let columna = match f.column() {
                gimli::ColumnType::LeftEdge => 0,
                gimli::ColumnType::Column(c) => c.get() as u32,
            };
            self.p.lineas.push(Linea { dir: f.address(), fin: f.end_sequence(), archivo, linea: f.line().map_or(0, |l| l.get() as u32), columna });
        }
        // Las secuencias de código descartado por el enlazador empiezan en cero.
        self.p.lineas.retain(|l| l.dir > 0xff);
        Ok(())
    }

    fn expresion(&self, e: Expression<R<'a>>) -> Ubicacion {
        let bruta = |e: &Expression<R<'a>>| Ubicacion::Expresion(e.0.slice()[..e.0.len().min(256)].to_vec());
        if e.0.is_empty() {
            return Ubicacion::Ninguna;
        }
        let mut ops = e.operations(self.u.encoding());
        let (Ok(Some(a)), Ok(None)) = (ops.next(), ops.next()) else { return bruta(&e) };
        match a {
            Operation::FrameOffset { offset } => Ubicacion::Marco(offset),
            Operation::Register { register } => Ubicacion::Registro(register.0),
            Operation::RegisterOffset { register, offset, .. } => Ubicacion::EnRegistro(register.0, offset),
            Operation::Address { address } => Ubicacion::Direccion(address),
            Operation::AddressIndex { index } => self.dw.address(self.u, index).map_or(Ubicacion::Ninguna, Ubicacion::Direccion),
            _ => bruta(&e),
        }
    }

    fn ubicacion(&self, d: &Die<'a>) -> Ubicacion {
        let Some(v) = d.attr_value(k::DW_AT_location) else { return Ubicacion::Ninguna };
        if let V::Exprloc(e) = v {
            return self.expresion(e);
        }
        let Ok(Some(mut it)) = self.dw.attr_locations(self.u, v) else { return Ubicacion::Ninguna };
        let mut t = vec![];
        while let Ok(Some(l)) = it.next() {
            t.push((l.range.begin, l.range.end, self.expresion(l.data)));
            if t.len() >= 4096 {
                break;
            }
        }
        Ubicacion::Tramos(t)
    }

    fn declaracion(&mut self, d: &Die<'a>) -> Decl {
        let de = [k::DW_AT_abstract_origin, k::DW_AT_specification].into_iter().find_map(|a| match d.attr_value(a)? {
            V::UnitRef(UnitOffset(o)) => Some(o),
            V::DebugInfoRef(o) => o.to_unit_offset(&self.u.header).map(|o| o.0),
            _ => None,
        });
        Decl {
            nombre: self.nombre(d),
            enlace: [k::DW_AT_linkage_name, k::DW_AT_MIPS_linkage_name].into_iter().find_map(|a| d.attr_value(a)).and_then(|v| self.texto(v)),
            tipo: self.tipo(d, k::DW_AT_type),
            de,
            no_retorna: d.attr_value(k::DW_AT_noreturn).is_some(),
            linea: Self::numero(d, k::DW_AT_decl_line).unwrap_or(0) as u32,
            archivo: match d.attr_value(k::DW_AT_decl_file) {
                Some(V::FileIndex(n)) => self.archivos.get(&n).copied(),
                _ => None,
            },
        }
    }

    fn entradas(&mut self) -> gimli::Result<()> {
        let u = self.u;
        let mut cur = u.entries();
        let mut pila: Vec<Marco> = vec![];
        while let Some(d) = cur.next_dfs()? {
            let nivel = d.depth().max(0) as usize;
            pila.truncate(nivel);
            pila.resize(nivel, Marco::Nada);
            let m = self.entrada(d, &pila);
            pila.push(m);
        }
        Ok(())
    }

    fn prefijo(pila: &[Marco]) -> String {
        pila.iter()
            .filter_map(|m| match m {
                Marco::Espacio(n) | Marco::Agregado(_, n) if !n.is_empty() => Some(n.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>()
            .join("::")
    }

    fn calificar(pila: &[Marco], n: String) -> String {
        let p = Self::prefijo(pila);
        if p.is_empty() || n.is_empty() { n } else { format!("{p}::{n}") }
    }

    fn entrada(&mut self, d: &Die<'a>, pila: &[Marco]) -> Marco {
        let lugar = d.offset().0;
        let padre = pila.last().cloned().unwrap_or(Marco::Nada);
        if matches!(padre, Marco::Omitir) {
            return Marco::Omitir;
        }
        // Una DIE dentro de un bloque léxico sigue perteneciendo a la función.
        let tam = |d: &Die<'a>| Self::numero(d, k::DW_AT_byte_size).unwrap_or(0);
        let t = d.tag();
        let definir = |s: &mut Self, t: Tipo| {
            let i = s.id(lugar);
            s.p.tipos[i as usize] = t;
            s.p.lugares.push((lugar + s.u.header.offset().0, i));
            i
        };
        match t {
            k::DW_TAG_namespace | k::DW_TAG_module => Marco::Espacio(self.nombre(d).unwrap_or_else(|| "(anónimo)".into())),
            k::DW_TAG_base_type => {
                let codificacion = match d.attr_value(k::DW_AT_encoding) {
                    Some(V::Encoding(e)) => match e {
                        k::DW_ATE_signed => Codificacion::Entero,
                        k::DW_ATE_unsigned | k::DW_ATE_address => Codificacion::Natural,
                        k::DW_ATE_float | k::DW_ATE_decimal_float => Codificacion::Flotante,
                        k::DW_ATE_boolean => Codificacion::Booleano,
                        k::DW_ATE_signed_char | k::DW_ATE_unsigned_char | k::DW_ATE_UTF => Codificacion::Caracter,
                        k::DW_ATE_complex_float => Codificacion::Complejo,
                        _ => Codificacion::Otra,
                    },
                    _ => Codificacion::Otra,
                };
                let nombre = self.nombre(d).unwrap_or_default();
                definir(self, Tipo::Base { nombre, tam: tam(d), codificacion });
                Marco::Nada
            }
            k::DW_TAG_unspecified_type => {
                definir(self, Tipo::Vacio);
                Marco::Nada
            }
            k::DW_TAG_pointer_type | k::DW_TAG_reference_type | k::DW_TAG_rvalue_reference_type | k::DW_TAG_const_type | k::DW_TAG_volatile_type | k::DW_TAG_restrict_type | k::DW_TAG_atomic_type | k::DW_TAG_ptr_to_member_type => {
                let x = self.tipo(d, k::DW_AT_type);
                let t = match t {
                    k::DW_TAG_reference_type | k::DW_TAG_rvalue_reference_type => Tipo::Referencia(x),
                    k::DW_TAG_const_type => Tipo::Constante(x),
                    k::DW_TAG_volatile_type => Tipo::Volatil(x),
                    k::DW_TAG_restrict_type | k::DW_TAG_atomic_type => Tipo::Alias { nombre: String::new(), tipo: x },
                    _ => Tipo::Puntero(x),
                };
                definir(self, t);
                Marco::Nada
            }
            k::DW_TAG_typedef | k::DW_TAG_template_alias => {
                let tipo = self.tipo(d, k::DW_AT_type);
                let nombre = Self::calificar(pila, self.nombre(d).unwrap_or_default());
                definir(self, Tipo::Alias { nombre, tipo });
                Marco::Nada
            }
            k::DW_TAG_structure_type | k::DW_TAG_class_type | k::DW_TAG_union_type | k::DW_TAG_interface_type => {
                let corto = self.nombre(d).unwrap_or_default();
                let clase = match t {
                    k::DW_TAG_union_type => ClaseAgregado::Union,
                    k::DW_TAG_class_type => ClaseAgregado::Clase,
                    _ => ClaseAgregado::Estructura,
                };
                let declaracion = d.attr_value(k::DW_AT_declaration).is_some();
                let nombre = Self::calificar(pila, corto.clone());
                let i = definir(self, Tipo::Agregado { clase, nombre, tam: tam(d), miembros: vec![], declaracion });
                Marco::Agregado(i, corto)
            }
            // Enumeraciones de Rust: `variant_part` contiene una `variant` por caso, con un único miembro.
            k::DW_TAG_variant_part => {
                if let Marco::Agregado(i, _) = padre
                    && let Tipo::Agregado { clase, .. } = &mut self.p.tipos[i as usize]
                {
                    *clase = ClaseAgregado::Variantes;
                }
                padre
            }
            k::DW_TAG_variant => padre,
            k::DW_TAG_member | k::DW_TAG_inheritance => {
                if let Marco::Agregado(i, _) = padre {
                    let tipo = self.tipo(d, k::DW_AT_type);
                    let nombre = self.nombre(d).unwrap_or_default();
                    let desp = match d.attr_value(k::DW_AT_data_member_location) {
                        Some(V::Exprloc(e)) => match e.operations(self.u.encoding()).next() {
                            Ok(Some(Operation::PlusConstant { value })) => value,
                            _ => 0,
                        },
                        Some(V::Sdata(v)) => v as u64,
                        Some(v) => v.udata_value().unwrap_or(0),
                        None => 0,
                    };
                    let bits = Self::numero(d, k::DW_AT_bit_size).map(|n| {
                        let ini = Self::numero(d, k::DW_AT_data_bit_offset).or_else(|| {
                            // DWARF 2 y 3 cuentan desde el bit más alto de la unidad de almacenamiento.
                            let alto = Self::numero(d, k::DW_AT_bit_offset)?;
                            (tam(d).max(4) * 8).checked_sub(alto.checked_add(n)?)
                        });
                        (ini.unwrap_or(0) as u32, n as u32)
                    });
                    // Un miembro estático no ocupa sitio.
                    let estatico = d.attr_value(k::DW_AT_external).is_some() && d.attr_value(k::DW_AT_data_member_location).is_none();
                    if let (Tipo::Agregado { miembros, .. }, false) = (&mut self.p.tipos[i as usize], estatico) {
                        miembros.push(Miembro { nombre, tipo, desp, bits, base: t == k::DW_TAG_inheritance });
                    }
                }
                Marco::Nada
            }
            k::DW_TAG_enumeration_type => {
                let nombre = Self::calificar(pila, self.nombre(d).unwrap_or_default());
                Marco::Enumeracion(definir(self, Tipo::Enumeracion { nombre, tam: tam(d), valores: vec![] }))
            }
            k::DW_TAG_enumerator => {
                if let Marco::Enumeracion(i) = padre {
                    let v = Self::numero(d, k::DW_AT_const_value).unwrap_or(0) as i64;
                    let nombre = self.nombre(d).unwrap_or_default();
                    if let Tipo::Enumeracion { valores, .. } = &mut self.p.tipos[i as usize] {
                        valores.push((nombre, v));
                    }
                }
                Marco::Nada
            }
            k::DW_TAG_array_type => {
                let elemento = self.tipo(d, k::DW_AT_type);
                Marco::Arreglo(definir(self, Tipo::Arreglo { elemento, dimensiones: vec![] }))
            }
            k::DW_TAG_subrange_type => {
                if let Marco::Arreglo(i) = padre {
                    let n = Self::numero(d, k::DW_AT_count).or_else(|| Self::numero(d, k::DW_AT_upper_bound).map(|n| n.wrapping_add(1)));
                    if let Tipo::Arreglo { dimensiones, .. } = &mut self.p.tipos[i as usize] {
                        dimensiones.push(n);
                    }
                }
                Marco::Nada
            }
            k::DW_TAG_subroutine_type => {
                let retorno = self.tipo(d, k::DW_AT_type);
                Marco::TipoFuncion(definir(self, Tipo::Funcion { retorno, parametros: vec![], variadica: false }))
            }
            k::DW_TAG_subprogram => self.funcion(d, pila),
            k::DW_TAG_lexical_block | k::DW_TAG_try_block | k::DW_TAG_catch_block => padre,
            k::DW_TAG_inlined_subroutine | k::DW_TAG_call_site | k::DW_TAG_GNU_call_site => Marco::Omitir,
            k::DW_TAG_unspecified_parameters => {
                match padre {
                    Marco::Funcion(i) => self.p.funciones[i].variadica = true,
                    Marco::TipoFuncion(i) => {
                        if let Tipo::Funcion { variadica, .. } = &mut self.p.tipos[i as usize] {
                            *variadica = true;
                        }
                    }
                    _ => {}
                }
                Marco::Nada
            }
            k::DW_TAG_formal_parameter | k::DW_TAG_variable => {
                let dec = self.declaracion(d);
                match padre {
                    Marco::Funcion(i) => {
                        let v = Variable { nombre: String::new(), tipo: None, ubicacion: self.ubicacion(d) };
                        let f = &mut self.p.funciones[i];
                        if t == k::DW_TAG_formal_parameter {
                            f.salidas += matches!(d.attr_value(k::DW_AT_variable_parameter), Some(V::Flag(true))) as u32;
                            f.parametros.push(v);
                            self.origen[i].1.push(lugar);
                        } else {
                            f.locales.push(v);
                            self.origen[i].2.push(lugar);
                        }
                    }
                    Marco::TipoFuncion(i) => {
                        if let Tipo::Funcion { parametros, .. } = &mut self.p.tipos[i as usize] {
                            parametros.push(dec.tipo);
                        }
                    }
                    _ if t == k::DW_TAG_variable => {
                        if let u @ Ubicacion::Direccion(_) = self.ubicacion(d) {
                            let r = self.heredar(&dec);
                            let nombre = Self::calificar(pila, r.nombre.unwrap_or_default());
                            self.p.globales.push(Variable { nombre, tipo: r.tipo, ubicacion: u });
                        }
                    }
                    _ => {}
                }
                self.decls.insert(lugar, dec);
                Marco::Nada
            }
            _ => Marco::Nada,
        }
    }

    fn funcion(&mut self, d: &Die<'a>, pila: &[Marco]) -> Marco {
        let mut dec = self.declaracion(d);
        dec.nombre = dec.nombre.map(|n| Self::calificar(pila, n));
        self.decls.insert(d.offset().0, dec);
        let mut rangos = vec![];
        if let Ok(mut it) = self.dw.die_ranges(self.u, d) {
            while let Ok(Some(r)) = it.next() {
                if r.begin > 0xff && r.end > r.begin {
                    rangos.push((r.begin, r.end));
                }
                if rangos.len() > 4096 {
                    break;
                }
            }
        }
        if rangos.is_empty() {
            return Marco::Omitir;
        }
        let entrada = match d.attr_value(k::DW_AT_entry_pc) {
            Some(V::Addr(a)) => rangos.iter().position(|r| r.0 == a).unwrap_or(0),
            _ => 0,
        };
        let (dir, fin) = rangos.remove(entrada);
        let marco = match d.attr_value(k::DW_AT_frame_base) {
            Some(V::Exprloc(e)) => {
                // `DW_OP_call_frame_cfa`
                if e.0.slice() == [0x9c] { None } else { Some(self.expresion(e)) }
            }
            _ => None,
        };
        self.p.funciones.push(FuncionDep { dir, fin, trozos: rangos, marco, ..Default::default() });
        self.origen.push((d.offset().0, vec![], vec![]));
        Marco::Funcion(self.p.funciones.len() - 1)
    }

    /// Completa una declaración con lo que dicen las que cita.
    fn heredar(&self, d: &Decl) -> Decl {
        let mut r = d.clone();
        let mut de = d.de;
        for _ in 0..8 {
            let Some(x) = de.and_then(|o| self.decls.get(&o)) else { break };
            r.nombre = r.nombre.or_else(|| x.nombre.clone());
            r.enlace = r.enlace.or_else(|| x.enlace.clone());
            r.tipo = r.tipo.or(x.tipo);
            r.no_retorna |= x.no_retorna;
            if r.linea == 0 {
                r.linea = x.linea;
            }
            r.archivo = r.archivo.or(x.archivo);
            de = x.de;
        }
        r
    }

    fn cerrar(&mut self) {
        for (i, (lugar, pars, locs)) in std::mem::take(&mut self.origen).into_iter().enumerate() {
            let r = self.decls.get(&lugar).map(|d| self.heredar(d)).unwrap_or_default();
            let vars = |v: Vec<usize>| v.into_iter().map(|l| self.decls.get(&l).map(|d| self.heredar(d)).unwrap_or_default()).collect::<Vec<_>>();
            let (pars, locs) = (vars(pars), vars(locs));
            let f = &mut self.p.funciones[i];
            f.nombre = r.nombre.unwrap_or_default();
            (f.enlace, f.retorno, f.no_retorna, f.linea, f.archivo) = (r.enlace, r.tipo, r.no_retorna, r.linea, r.archivo);
            for (v, r) in f.parametros.iter_mut().chain(&mut f.locales).zip(pars.into_iter().chain(locs)) {
                (v.nombre, v.tipo) = (r.nombre.unwrap_or_default(), r.tipo);
            }
        }
    }
}
