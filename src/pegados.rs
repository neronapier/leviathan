//! Datos pegados detrás de un ejecutable: instaladores, juegos y cargadores guardan ahí lo que de verdad llevan.
//! El programa acaba donde dicen sus propias tablas; lo que sigue se mide y se reconoce.
use goblin::{mach::{load_command::CommandVariant as C, Mach}, Object};
use memchr::memmem;

#[derive(Debug)]
pub struct Pegado {
    pub desde: usize,
    pub largo: usize,
    pub que: String,
    /// Dónde empieza algo que se sabe abrir.
    pub abre: Option<usize>,
}
impl Pegado {
    pub fn describir(&self, total: usize) -> String {
        let parte = 100.0 * self.largo as f64 / total.max(1) as f64;
        let n = if self.largo < 1 << 20 { format!("{} bytes", self.largo) } else { format!("{:.1} MB", self.largo as f64 / 1e6) };
        format!("detrás del programa hay {n} pegados, el {parte:.0} % del archivo: {}{}", self.que, if self.abre.is_some() { ", que se abre aparte" } else { "" })
    }
}

/// Tramos del archivo que son del programa. `None` si no es un ejecutable con esos datos.
fn propios(b: &[u8]) -> Option<Vec<(usize, usize)>> {
    let mut v = vec![];
    let mut pon = |i: u64, n: u64| if n > 0 { v.push((i as usize, i.saturating_add(n).min(b.len() as u64) as usize)) };
    match Object::parse(b).ok()? {
        Object::PE(pe) => {
            let o = pe.header.optional_header?;
            pon(0, o.windows_fields.size_of_headers as u64);
            pe.sections.iter().for_each(|s| pon(s.pointer_to_raw_data as u64, s.size_of_raw_data as u64));
            // MinGW deja su tabla de símbolos detrás de las secciones, con los textos a continuación.
            let c = &pe.header.coff_header;
            if c.pointer_to_symbol_table != 0 {
                let (i, n) = (c.pointer_to_symbol_table as u64, c.number_of_symbol_table as u64 * 18);
                let t = b.get((i + n) as usize..).and_then(|t| t.first_chunk::<4>()).map_or(0, |x| u32::from_le_bytes(*x) as u64);
                pon(i, n + t);
            }
            // La firma digital va siempre fuera de las secciones, y aquí la posición es del archivo.
            if let Some(t) = o.data_directories.get_certificate_table() { pon(t.virtual_address as u64, t.size as u64) }
            if let Some(d) = pe.debug_data.as_ref() { d.entries().flatten().for_each(|d| pon(d.pointer_to_raw_data as u64, d.size_of_data as u64)) }
        }
        Object::Elf(e) => {
            let h = &e.header;
            pon(0, h.e_ehsize as u64);
            pon(h.e_phoff, h.e_phentsize as u64 * h.e_phnum as u64);
            pon(h.e_shoff, h.e_shentsize as u64 * e.section_headers.len().max(h.e_shnum as usize) as u64);
            e.program_headers.iter().for_each(|p| pon(p.p_offset, p.p_filesz));
            e.section_headers.iter().filter(|s| s.sh_type != goblin::elf::section_header::SHT_NOBITS).for_each(|s| pon(s.sh_offset, s.sh_size));
        }
        Object::Mach(Mach::Binary(m)) if m.header.filetype != goblin::mach::header::MH_OBJECT => {
            pon(0, 32 + m.header.sizeofcmds as u64);
            for c in &m.load_commands {
                match &c.command {
                    C::Segment32(s) => pon(s.fileoff as u64, s.filesize as u64),
                    C::Segment64(s) => pon(s.fileoff, s.filesize),
                    C::Symtab(s) => {
                        pon(s.symoff as u64, s.nsyms as u64 * if m.is_64 { 16 } else { 12 });
                        pon(s.stroff as u64, s.strsize as u64);
                    }
                    C::CodeSignature(s) => pon(s.dataoff as u64, s.datasize as u64),
                    _ => {}
                }
            }
        }
        Object::Mach(Mach::Fat(f)) => {
            pon(0, 8 + f.narches as u64 * 20);
            f.iter_arches().flatten().for_each(|a| pon(a.offset as u64, a.size as u64));
        }
        _ => return None,
    }
    Some(v)
}

/// Lo que solo quiere decir algo detrás de un programa; lo demás está en la tabla de firmas.
const SOLO_AQUI: [(&[u8], &str); 2] = [
    (b"zlb\x1a", "instalador de Inno Setup, que todavía no se abre"),
    (b"\xfe\xed\xfa\xce\xca\xfe\xba\xbe", "datos de depuración"),
];
/// Va en medio de una frase; las siglas se quedan como están.
fn minuscula(t: &str) -> String {
    let mut l = t.chars();
    match (l.next(), l.clone().next()) { (Some(a), Some(b)) if b.is_lowercase() => a.to_lowercase().chain(l).collect(), _ => t.into() }
}
fn que_es(b: &[u8], desde: usize, hasta: usize) -> (String, Option<usize>) {
    let r = &b[desde..hasta];
    let cerca = &r[..r.len().min(1 << 20)];
    let sin_relleno = desde + r.iter().position(|c| *c != 0).unwrap_or(0);
    // Un poco más adentro, detrás de una configuración o de un relleno.
    let hallados = crate::firmas::dentro(cerca, 64);
    let sitios = hallados.iter().filter(|x| x.1.se_extrae()).map(|x| desde + x.0);
    // Las posiciones de un MPQ cuentan desde un múltiplo de 512 del archivo.
    for i in [desde, sin_relleno].into_iter().chain(sitios) {
        if let Some(f) = lev_paquetes::reconocer(&b[i..hasta]) { return (f.into(), Some(i)) }
    }
    let t = crate::identificar::identificar_bytes(&b[sin_relleno..hasta]);
    if matches!(t.clase, crate::identificar::Clase::Nativo | crate::identificar::Clase::Bytecode) && !t.motor.is_some_and(|m| m.nombre == "lev-js") { return (format!("otro programa ({})", t.formato), Some(sin_relleno)) }
    let primera = crate::firmas::de(&b[sin_relleno..hasta]).into_iter().chain(hallados.iter().map(|x| x.1)).find(|f| f.no_se_extrae() || f.grupo == crate::firmas::Grupo::Programa);
    if let Some(f) = primera { return (if f.no_se_extrae() { format!("{}, que todavía no se abre", minuscula(f.nombre)) } else { minuscula(f.nombre) }, None) }
    if let Some(x) = SOLO_AQUI.iter().find(|x| memmem::find(cerca, x.0).is_some()) { return (x.1.into(), None) }
    let r = &b[sin_relleno..hasta];
    if let Some(f) = lev_recursos::reconocer(r) { return (f.into(), Some(sin_relleno)) }
    if crate::identificar::parece(r).is_some_and(|x| x.0 == "Texto") { return ("texto".into(), None) }
    (format!("no se reconoce; empieza por {}", r.iter().take(8).map(|c| format!("{c:02x}")).collect::<Vec<_>>().join(" ")), None)
}

/// El mayor tramo de datos ajenos al programa, si lo hay.
pub fn buscar(b: &[u8]) -> Option<Pegado> {
    if ![&b"MZ"[..], b"\x7fELF", b"\xca\xfe\xba\xbe", b"\xfe\xed\xfa", b"\xce\xfa\xed\xfe", b"\xcf\xfa\xed\xfe"].iter().any(|m| b.starts_with(m)) { return None }
    // Una clase de Java empieza como un Mach-O universal, pero ahí va su versión.
    if b.starts_with(b"\xca\xfe\xba\xbe") && b.get(4..8).is_none_or(|n| n[..3] != [0; 3] || n[3] > 40) { return None }
    let mut v = propios(b)?;
    v.sort_unstable();
    // Solo cuenta lo de detrás del cuerpo: entre secciones hay relleno. Una firma digital puede ir después de lo pegado.
    let firma = match Object::parse(b) { Ok(Object::PE(pe)) => pe.header.optional_header.and_then(|o| o.data_directories.get_certificate_table().copied()).filter(|t| t.size > 0).map(|t| t.virtual_address as usize), _ => None };
    let cuerpo = v.iter().filter(|x| Some(x.0) != firma).map(|x| x.1).max()?;
    let (ini, fin) = v.iter().find(|x| Some(x.0) == firma).copied().unwrap_or((b.len(), b.len()));
    [(cuerpo, ini.max(cuerpo)), (fin.max(cuerpo), b.len())].into_iter().filter(|(a, z)| a < z && b[*a..*z].iter().any(|c| *c != 0)).max_by_key(|(a, z)| z - a).map(|(desde, hasta)| {
        let (que, abre) = que_es(b, desde, hasta);
        Pegado { desde, largo: hasta - desde, que, abre }
    })
}
