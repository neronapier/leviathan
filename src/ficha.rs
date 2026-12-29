//! Ficha técnica de un archivo: qué es, con qué se hizo y si se puede decompilar.
use crate::bruto::Maquina;
use crate::identificar::{identificar_bytes, Clase};
use crate::lenguaje;
use goblin::{mach::Mach, Object};
use memchr::memmem;
use serde::{Deserialize, Serialize};

pub const BRUTO: &str = "Código máquina sin formato";

#[derive(Serialize, Deserialize, Debug)]
pub struct Ficha {
    pub formato: String,
    pub arquitectura: String,
    pub tipo: String,
    pub compilador: String,
    pub lenguaje: String,
    pub pistas: Vec<String>,
    /// Compresor o protector detectado: hay que retirarlo antes de analizar.
    pub proteccion: Option<String>,
    pub decompilable: String,
}

fn compilador(b: &[u8], v: &lenguaje::Vista, leng: &str) -> String {
    if let (Ok(Object::PE(pe)), false) = (Object::parse(b), ["Go", "Rust", "Delphi", "Free Pascal"].contains(&leng)) {
        let cab = pe.header.dos_header.pe_pointer as usize;
        // La cabecera «Rich» solo la escribe el enlazador de Microsoft.
        if b.get(..cab).is_some_and(|d| memmem::find(d, b"Rich").is_some()) {
            let v = pe.header.optional_header.map(|o| (o.standard_fields.major_linker_version, o.standard_fields.minor_linker_version));
            return v.map_or("Microsoft Visual C++".into(), |(a, m)| format!("Microsoft Visual C++ (enlazador {a}.{m:02})"));
        }
    }
    lenguaje::compilador(b, v, leng).unwrap_or_else(|| "No identificado".into())
}

fn tipo_y_formato(b: &[u8]) -> Option<(String, String)> {
    Some(match Object::parse(b).unwrap_or(Object::Unknown(0)) {
        Object::PE(pe) => {
            let sub = pe.header.optional_header.map_or(0, |o| o.windows_fields.subsystem);
            let tipo = if pe.header.coff_header.characteristics & 0x2000 != 0 {
                "DLL (biblioteca)"
            } else {
                match sub {
                    1 => "Controlador o programa nativo de Windows",
                    2 => "EXE (con ventanas)",
                    3 => "EXE (consola)",
                    10..=13 => "Aplicación EFI",
                    _ => "EXE",
                }
            };
            (if pe.is_64 { "PE32+" } else { "PE32" }.into(), tipo.into())
        }
        Object::Elf(e) => {
            let modinfo = e.section_headers.iter().any(|s| e.shdr_strtab.get_at(s.sh_name) == Some(".modinfo"));
            let tipo = match e.header.e_type {
                1 if modinfo => "Módulo del núcleo de Linux",
                1 => "Archivo objeto",
                2 => "Ejecutable",
                // Un PIE estático no tiene intérprete, pero sí la marca DF_1_PIE.
                3 if e.interpreter.is_some() || e.dynamic.as_ref().is_some_and(|d| d.info.flags_1 & 0x0800_0000 != 0) => "Ejecutable (PIE)",
                3 => "Biblioteca compartida (.so)",
                _ => "Otro",
            };
            (if e.is_64 { "ELF64" } else { "ELF32" }.into(), tipo.into())
        }
        Object::Mach(Mach::Binary(m)) => {
            let tipo = match m.header.filetype {
                1 => "Archivo objeto",
                2 => "Ejecutable",
                6 => "Biblioteca dinámica (.dylib)",
                8 => "Complemento (bundle)",
                _ => "Otro",
            };
            (if m.is_64 { "Mach-O 64" } else { "Mach-O 32" }.into(), tipo.into())
        }
        _ if crate::identificar::objeto_coff(b).is_some() => ("COFF".into(), "Archivo objeto".into()),
        _ => return None,
    })
}

/// Ficha de un juego hecho con un motor conocido.
pub fn de_juego(d: &lev_juegos::Deteccion) -> Ficha {
    use lev_juegos::Motor::*;
    let motor = crate::juegos::nombre(d.motor);
    Ficha {
        formato: format!("Juego de {motor}"),
        arquitectura: "No aplica".into(),
        tipo: "Juego".into(),
        compilador: [motor, &d.version, d.variante.unwrap_or("")].iter().filter(|x| !x.is_empty()).copied().collect::<Vec<_>>().join(" "),
        lenguaje: crate::juegos::lenguaje(d.motor).into(),
        pistas: d.evidencias.clone(),
        proteccion: (!d.cifrado.is_empty()).then(|| d.cifrado.join("; ")),
        decompilable: match d.motor {
            Unreal | Godot | Cocos if !d.cifrado.is_empty() => "Se abren sus contenedores; lo cifrado, si das la clave del juego".into(),
            _ => "Se abren sus contenedores: guiones, escenas y recursos".into(),
        },
    }
}

/// Ficha de un contenedor suelto de Unreal.
pub fn de_contenedor(c: lev_juegos::unreal::suelto::Contenedor) -> Ficha {
    let decompilable = match (&c.cifrado, &c.entrada) {
        (Some(_), Ok(_)) => "Está cifrado: se extrae si das la clave del juego".into(),
        (_, Err(e)) => format!("No: {e}"),
        _ => "No es código compilado: se extraen sus Blueprints, mallas, texturas, sonidos y textos".into(),
    };
    Ficha { formato: c.formato, tipo: "Recursos de un juego".into(), compilador: "Unreal Engine".into(), pistas: c.pistas, proteccion: c.cifrado, decompilable, ..de_recursos() }
}

/// Ficha del proyecto que relaciona los programas analizados.
pub fn de_proyecto() -> Ficha {
    Ficha { formato: "Archivos de código".into(), tipo: "Proyecto".into(), decompilable: "Ya está decompilado: ordena y relaciona lo recuperado".into(), ..de_recursos() }
}

/// Ficha del conjunto de recursos de un paquete.
pub fn de_recursos() -> Ficha {
    let no = || "No aplica".to_string();
    Ficha { formato: "Varios".into(), arquitectura: no(), tipo: "Recursos".into(), compilador: no(), lenguaje: no(), pistas: vec![], proteccion: None, decompilable: "No es código: se describe y se convierte a formatos abiertos".into() }
}

/// Procesadores cuyo código máquina se decompila, en una frase.
fn procesadores() -> String {
    let v = Maquina::TODAS.map(Maquina::nombre);
    let (ultimo, resto) = v.split_last().unwrap_or((&"", &[]));
    format!("{} y {ultimo}", resto.join(", "))
}

pub fn analizar(b: &[u8]) -> Ficha {
    let t = identificar_bytes(b);
    let (formato, tipo) = tipo_y_formato(b).unwrap_or_else(|| {
        let tipo = match t.clase {
            Clase::Paquete => "Paquete o archivo comprimido",
            Clase::Bytecode if t.motor.is_some_and(|m| m.nombre == "lev-js") => "Código fuente",
            Clase::Bytecode => "Bytecode",
            Clase::Nativo => "Ejecutable",
            Clase::Desconocido => "No es un programa reconocido",
        };
        (t.formato.clone(), tipo.into())
    });
    let mut f = Ficha {
        formato,
        arquitectura: t.arquitectura.clone().unwrap_or_else(|| "No aplica".into()),
        tipo,
        compilador: "No aplica".into(),
        lenguaje: "No aplica".into(),
        pistas: vec![],
        proteccion: None,
        decompilable: String::new(),
    };
    match t.clase {
        Clase::Nativo => {
            let v = lenguaje::Vista::nueva(b);
            let d = lenguaje::detectar(b, &v);
            let leng = d.first().map_or("No identificado", |d| d.lenguaje);
            f.compilador = compilador(b, &v, leng);
            f.pistas = d.first().map(|d| d.pistas.clone()).unwrap_or_default();
            // Los que envuelven a otro programa ya lo dicen.
            if ![lenguaje::PYINSTALLER, lenguaje::JAR, lenguaje::BUNDLE].contains(&leng) && let Some(p) = crate::pegados::buscar(b) { f.pistas.push(p.describir(b.len())) }
            // Sin excepciones, RTTI ni biblioteca estándar, C++ no se distingue de C.
            let nombre = lenguaje::nombre(&d).unwrap_or_else(|| leng.into());
            f.lenguaje = match leng {
                "C" => "C (o C++ sin rastros propios)".into(),
                "No identificado" if ["Microsoft", "clang", "GCC"].iter().any(|c| f.compilador.starts_with(c)) => "C o C++".into(),
                _ => nombre,
            };
            f.proteccion = lenguaje::proteccion(b, &v).map(String::from);
            f.decompilable = match (leng, &f.proteccion) {
                (_, Some(p)) => format!("Solo tras retirar la protección ({p})"),
                (lenguaje::PYINSTALLER, _) => "Sí, a Python".into(),
                (lenguaje::JAR, _) => "Sí, a Java".into(),
                (lenguaje::BUNDLE, _) => "Sí, a C#".into(),
                _ if Maquina::TODAS.iter().any(|m| m.nombre() == f.arquitectura) || f.formato.starts_with("Mach-O universal") => "Sí, a C, con verificación".into(),
                _ => format!("Todavía no: por ahora solo código máquina {}", procesadores()),
            };
        }
        Clase::Bytecode => {
            if b.starts_with(b"MZ") && let Some(p) = crate::pegados::buscar(b) { f.pistas.push(p.describir(b.len())) }
            if let Some(m) = t.motor {
                (f.lenguaje, f.compilador, f.decompilable) = (m.lenguaje.into(), m.compilador.into(), format!("Sí, a {}", m.salida));
                if let Some((c, falta)) = lev_jsbc::describir(b) {
                    f.compilador = c;
                    if let Some(e) = falta { f.decompilable = format!("No: {e}") }
                }
            }
            if f.formato.starts_with("PE") {
                f.formato += " (.NET)";
            }
        }
        Clase::Paquete => f.decompilable = "Se extrae y se analiza cada programa que contenga".into(),
        Clase::Desconocido if lev_juegos::unity::es(b) => {
            f.formato = if lev_juegos::unity::paquete::es(b) { "Paquete de recursos de Unity" } else { "Archivo de objetos de Unity" }.into();
            (f.tipo, f.decompilable) = ("Recursos de un juego".into(), "No es código: se extraen sus texturas, sprites, mallas, sonidos y textos".into());
        }
        Clase::Desconocido if let Some(c) = crate::juegos::de_unreal(b) => return de_contenedor(c),
        Clase::Desconocido => match lev_recursos::reconocer(b).filter(|_| !crate::identificar::parece(b).is_some_and(|x| x.2)) {
            Some(r) => (f.formato, f.tipo, f.decompilable) = (r.into(), "Recurso".into(), "No es código: se describe y se convierte a formatos abiertos".into()),
            None => match crate::identificar::parece(b) {
                Some((n, porque, _)) => {
                    (f.formato, f.decompilable) = (n.into(), format!("No: {porque}"));
                    if let Some(x) = crate::firmas::de(b) { f.tipo = x.grupo.nombre().into() }
                }
                None => {
                    let v = crate::firmas::mirar(b);
                    (f.pistas, f.decompilable) = (v.pistas, format!("No: {}", v.conclusion));
                }
            },
        },
    }
    if matches!(t.clase, Clase::Paquete | Clase::Desconocido) && let Some(c) = crate::firmas::cifrado(b) {
        f.proteccion = Some(format!("Cifrado: {}. Para abrirlo hace falta {}", c.con, c.falta));
    }
    f
}

impl std::fmt::Display for Ficha {
    fn fmt(&self, o: &mut std::fmt::Formatter) -> std::fmt::Result {
        writeln!(o, "  Formato:       {}", self.formato)?;
        writeln!(o, "  Arquitectura:  {}", self.arquitectura)?;
        writeln!(o, "  Tipo:          {}", self.tipo)?;
        writeln!(o, "  Compilador:    {}", self.compilador)?;
        writeln!(o, "  Lenguaje:      {}", self.lenguaje)?;
        if !self.pistas.is_empty() {
            writeln!(o, "  Pistas:        {}", self.pistas.join(", "))?;
        }
        if let Some(p) = &self.proteccion {
            writeln!(o, "  Protección:    {p}")?;
        }
        write!(o, "  Decompilable:  {}", self.decompilable)
    }
}
