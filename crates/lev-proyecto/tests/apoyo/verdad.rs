//! Verdad conocida desde el DWARF y los símbolos del mismo binario antes de `strip`.
use gimli::{AttributeValue as A, DebuggingInformationEntry as Die, Reader};
use object::{Object, ObjectSection, ObjectSymbol};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};

type R<'a> = gimli::EndianSlice<'a, gimli::LittleEndian>;

#[derive(Default, Debug, Clone)]
pub struct FuncionReal {
    pub nombre: String,
    pub modulo: String,
    /// Parámetro entero n -> estructura a la que apunta.
    pub params: BTreeMap<u16, String>,
}
#[derive(Default, Debug)]
pub struct Verdad {
    pub func: BTreeMap<u64, FuncionReal>,
    /// Campos escalares: desplazamiento, ancho. Vectores internos desplegados hasta 4096 bytes.
    pub tipos: HashMap<String, BTreeSet<(u64, u8)>>,
}

struct Cu<'a, 'b> {
    d: &'b gimli::Dwarf<R<'a>>,
    u: &'b gimli::Unit<R<'a>>,
}
impl<'a> Cu<'a, '_> {
    fn die(&self, o: gimli::UnitOffset) -> Option<Die<R<'a>>> {
        self.u.entry(o).ok()
    }
    fn nombre(&self, e: &Die<R<'a>>) -> Option<String> {
        let v = e.attr_value(gimli::DW_AT_name)?;
        Some(self.d.attr_string(self.u, v).ok()?.to_string_lossy().into_owned())
    }
    fn refe(&self, e: &Die<R<'a>>, at: gimli::DwAt) -> Option<Die<R<'a>>> {
        match e.attr_value(at)? {
            A::UnitRef(o) => self.die(o),
            A::DebugInfoRef(o) => self.die(o.to_unit_offset(&self.u.header)?),
            _ => None,
        }
    }
    /// Quita typedef, const y volatile.
    fn pelado(&self, mut e: Die<R<'a>>) -> Option<Die<R<'a>>> {
        for _ in 0..20 {
            match e.tag() {
                gimli::DW_TAG_typedef | gimli::DW_TAG_const_type | gimli::DW_TAG_volatile_type | gimli::DW_TAG_restrict_type | gimli::DW_TAG_atomic_type => e = self.refe(&e, gimli::DW_AT_type)?,
                _ => return Some(e),
            }
        }
        None
    }
    fn tam(&self, e: &Die<R<'a>>) -> u64 {
        e.attr_value(gimli::DW_AT_byte_size).and_then(|v| v.udata_value()).unwrap_or(0)
    }
    fn hijos(&self, o: gimli::UnitOffset) -> Vec<Die<R<'a>>> {
        let mut v = vec![];
        let Ok(mut t) = self.u.entries_tree(Some(o)) else { return v };
        let Ok(r) = t.root() else { return v };
        let mut c = r.children();
        while let Ok(Some(x)) = c.next() { v.push(x.entry().clone()) }
        v
    }
    fn campos(&self, e: Die<R<'a>>, base: u64, prof: u32, s: &mut BTreeSet<(u64, u8)>) {
        let Some(e) = self.pelado(e) else { return };
        if prof > 8 || base > 4096 { return }
        match e.tag() {
            gimli::DW_TAG_structure_type | gimli::DW_TAG_class_type | gimli::DW_TAG_union_type => for h in self.hijos(e.offset()) {
                if !matches!(h.tag(), gimli::DW_TAG_member | gimli::DW_TAG_inheritance) || h.attr(gimli::DW_AT_external).is_some() { continue }
                let o = h.attr_value(gimli::DW_AT_data_member_location).and_then(|v| v.udata_value()).unwrap_or(0);
                if let Some(t) = self.refe(&h, gimli::DW_AT_type) {
                    // Campo de bits: vale su unidad de almacenamiento.
                    if let Some(b) = h.attr_value(gimli::DW_AT_data_bit_offset).and_then(|v| v.udata_value()) {
                        let w = self.pelado(t).map_or(4, |t| self.tam(&t)).max(1);
                        s.insert((base + b / 8 / w * w, w as u8));
                    } else { self.campos(t, base + o, prof + 1, s) }
                }
            },
            gimli::DW_TAG_array_type => {
                let n: u64 = self.hijos(e.offset()).iter().filter(|h| h.tag() == gimli::DW_TAG_subrange_type).map(|h| h.attr_value(gimli::DW_AT_count).and_then(|v| v.udata_value()).or(h.attr_value(gimli::DW_AT_upper_bound).and_then(|v| v.udata_value()).map(|x| x.wrapping_add(1))).unwrap_or(0)).product();
                let Some(t) = self.refe(&e, gimli::DW_AT_type).and_then(|t| self.pelado(t)) else { return };
                let w = self.tam(&t).max(if t.tag() == gimli::DW_TAG_pointer_type { 8 } else { 0 });
                if w == 0 { return }
                for k in 0..n.min(4096 / w) { self.campos(t.clone(), base + k * w, prof + 1, s) }
            }
            gimli::DW_TAG_pointer_type | gimli::DW_TAG_reference_type | gimli::DW_TAG_rvalue_reference_type => { s.insert((base, 8)); }
            _ => { let w = self.tam(&e); if w > 0 && w <= 16 { s.insert((base, w as u8)); } }
        }
    }
}

pub fn leer(datos: &[u8]) -> Verdad {
    let o = object::File::parse(datos).unwrap();
    let mut v = Verdad::default();
    let clones: HashMap<u64, bool> = o.symbols().filter(|s| s.is_definition()).filter_map(|s| Some((s.address(), s.name().ok()?.contains(".isra") || s.name().ok()?.contains(".constprop") || s.name().ok()?.contains(".part")))).collect();
    let nombres: HashMap<u64, String> = o.symbols().filter(|s| s.kind() == object::SymbolKind::Text && s.is_definition()).filter_map(|s| Some((s.address(), s.name().ok()?.to_string()))).collect();
    let carga = |id: gimli::SectionId| -> Result<Cow<[u8]>, gimli::Error> { Ok(o.section_by_name(id.name()).and_then(|s| s.uncompressed_data().ok()).unwrap_or_default()) };
    let sec = gimli::DwarfSections::load(carga).unwrap();
    let d = sec.borrow(|s| gimli::EndianSlice::new(s, gimli::LittleEndian));
    let mut it = d.units();
    while let Ok(Some(h)) = it.next() {
        let u = d.unit(h).unwrap();
        let c = Cu { d: &d, u: &u };
        let modulo = u.name.map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let mut cur = u.entries();
        while let Ok(Some(e)) = cur.next_dfs() {
            if e.tag() != gimli::DW_TAG_subprogram { continue }
            let e = e.clone();
            let ini = match e.attr_value(gimli::DW_AT_low_pc) {
                Some(A::Addr(a)) => a,
                Some(A::DebugAddrIndex(i)) => d.address(&u, i).unwrap_or(0),
                _ => match d.die_ranges(&u, &e).ok().and_then(|mut r| r.next().ok().flatten()) { Some(r) => r.begin, None => continue },
            };
            let mut raiz = e.clone();
            for _ in 0..4 {
                if let Some(x) = c.refe(&raiz, gimli::DW_AT_abstract_origin).or_else(|| c.refe(&raiz, gimli::DW_AT_specification)) { raiz = x } else { break }
            }
            let mut f = FuncionReal { nombre: nombres.get(&ini).cloned().or(c.nombre(&raiz)).unwrap_or_default(), modulo: modulo.clone(), params: BTreeMap::new() };
            let grande = [&e, &raiz].into_iter().chain(c.refe(&e, gimli::DW_AT_abstract_origin).as_ref()).find_map(|x| c.refe(x, gimli::DW_AT_type)).and_then(|t| c.pelado(t)).is_some_and(|t| matches!(t.tag(), gimli::DW_TAG_structure_type | gimli::DW_TAG_class_type | gimli::DW_TAG_union_type));
            if !clones.get(&ini).copied().unwrap_or(false) && !grande {
                let mut n = 0u16;
                for p in c.hijos(e.offset()).into_iter().filter(|x| x.tag() == gimli::DW_TAG_formal_parameter) {
                    let mut t = c.refe(&p, gimli::DW_AT_type);
                    let mut q = p;
                    for _ in 0..3 { if t.is_none() { match c.refe(&q, gimli::DW_AT_abstract_origin) { Some(x) => { t = c.refe(&x, gimli::DW_AT_type); q = x } None => break } } }
                    let Some(t) = t.and_then(|t| c.pelado(t)) else { break };
                    match t.tag() {
                        gimli::DW_TAG_pointer_type | gimli::DW_TAG_reference_type => {
                            if let Some(s) = c.refe(&t, gimli::DW_AT_type).and_then(|s| { let n = c.nombre(&s); let s = c.pelado(s)?; matches!(s.tag(), gimli::DW_TAG_structure_type | gimli::DW_TAG_class_type | gimli::DW_TAG_union_type).then(|| (c.nombre(&s).or(n), s)) }) {
                                let mut fs = BTreeSet::new();
                                let nom = s.0.unwrap_or_else(|| format!("anonimo_{:x}", s.1.offset().0));
                                if !v.tipos.contains_key(&nom) {
                                    c.campos(s.1, 0, 0, &mut fs);
                                    if !fs.is_empty() { v.tipos.insert(nom.clone(), fs); }
                                }
                                if n < 6 { f.params.insert(n, nom); }
                            }
                            n += 1;
                        }
                        gimli::DW_TAG_structure_type | gimli::DW_TAG_class_type | gimli::DW_TAG_union_type => break,
                        gimli::DW_TAG_base_type if matches!(t.attr_value(gimli::DW_AT_encoding), Some(A::Encoding(gimli::DW_ATE_float))) => {}
                        _ => n += 1,
                    }
                }
            }
            v.func.insert(ini, f);
        }
    }
    let _ = R::len;
    v
}
