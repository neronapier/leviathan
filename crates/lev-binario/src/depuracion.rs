//! Modelo de la información de depuración, común a DWARF y PDB.

/// Índice en `Depuracion::tipos`.
pub type IdTipo = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Codificacion {
    Entero,
    Natural,
    Flotante,
    Booleano,
    Caracter,
    Complejo,
    Otra,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaseAgregado {
    Estructura,
    Clase,
    Union,
    /// Enumeración con datos de Rust: las variantes son miembros solapados.
    Variantes,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Miembro {
    pub nombre: String,
    pub tipo: Option<IdTipo>,
    pub desp: u64,
    /// (primer bit contado desde `desp`, bits) si es un campo de bits.
    pub bits: Option<(u32, u32)>,
    /// Clase base y no un campo.
    pub base: bool,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub enum Tipo {
    #[default]
    Desconocido,
    Vacio,
    Base { nombre: String, tam: u64, codificacion: Codificacion },
    /// `None` es `void *`.
    Puntero(Option<IdTipo>),
    Referencia(Option<IdTipo>),
    Constante(Option<IdTipo>),
    Volatil(Option<IdTipo>),
    Arreglo { elemento: Option<IdTipo>, dimensiones: Vec<Option<u64>> },
    Agregado { clase: ClaseAgregado, nombre: String, tam: u64, miembros: Vec<Miembro>, declaracion: bool },
    Enumeracion { nombre: String, tam: u64, valores: Vec<(String, i64)> },
    Alias { nombre: String, tipo: Option<IdTipo> },
    Funcion { retorno: Option<IdTipo>, parametros: Vec<Option<IdTipo>>, variadica: bool },
}

#[derive(Clone, Debug, PartialEq, Default)]
pub enum Ubicacion {
    /// El compilador la eliminó o no dice dónde está.
    #[default]
    Ninguna,
    /// Desplazamiento desde la base del marco de la función.
    Marco(i64),
    /// En un registro, con la numeración de `Depuracion::registros`.
    Registro(u16),
    /// En memoria, a tantos bytes de un registro.
    EnRegistro(u16, i64),
    Direccion(u64),
    /// Cambia según el tramo de código `[inicio, fin)`.
    Tramos(Vec<(u64, u64, Ubicacion)>),
    /// Expresión DWARF que no tiene una forma más simple.
    Expresion(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Variable {
    pub nombre: String,
    pub tipo: Option<IdTipo>,
    pub ubicacion: Ubicacion,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct FuncionDep {
    /// Con sus espacios de nombres y clase.
    pub nombre: String,
    /// Nombre decorado, si lo hay.
    pub enlace: Option<String>,
    pub dir: u64,
    pub fin: u64,
    /// Otros tramos de código de la misma función.
    pub trozos: Vec<(u64, u64)>,
    /// `None` es `void`.
    pub retorno: Option<IdTipo>,
    pub parametros: Vec<Variable>,
    /// Los últimos `parametros` que son en realidad resultados, como los declara Go.
    pub salidas: u32,
    pub locales: Vec<Variable>,
    pub variadica: bool,
    pub no_retorna: bool,
    /// Base a la que se refiere `Ubicacion::Marco`. `None`: el CFA, es decir, SP antes de la llamada.
    pub marco: Option<Ubicacion>,
    pub archivo: Option<u32>,
    pub linea: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Linea {
    pub dir: u64,
    /// Marca el final de una secuencia: desde aquí no hay línea conocida.
    pub fin: bool,
    pub archivo: u32,
    pub linea: u32,
    pub columna: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Registros {
    #[default]
    Dwarf,
    /// Numeración CV_* de CodeView.
    CodeView,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Depuracion {
    pub registros: Registros,
    pub tipos: Vec<Tipo>,
    /// Ordenadas por dirección.
    pub funciones: Vec<FuncionDep>,
    /// Variables globales, con `Ubicacion::Direccion`.
    pub globales: Vec<Variable>,
    pub archivos: Vec<String>,
    /// Ordenadas por dirección.
    pub lineas: Vec<Linea>,
    pub notas: Vec<String>,
}

impl Depuracion {
    pub fn funcion(&self, dir: u64) -> Option<&FuncionDep> {
        let i = self.funciones.partition_point(|f| f.dir < dir);
        self.funciones.get(i).filter(|f| f.dir == dir)
    }

    /// Línea a la que pertenece una dirección.
    pub fn linea(&self, dir: u64) -> Option<&Linea> {
        let i = self.lineas.partition_point(|l| l.dir <= dir);
        self.lineas[..i].last().filter(|l| !l.fin)
    }

    /// Tipo en sintaxis de C, para mostrar.
    pub fn texto(&self, t: Option<IdTipo>) -> String {
        self.escribir(t, String::new(), 0)
    }

    fn escribir(&self, t: Option<IdTipo>, dentro: String, nivel: u32) -> String {
        let con = |base: &str| if dentro.is_empty() { base.to_string() } else { format!("{base} {dentro}") };
        let Some(t) = t.and_then(|t| self.tipos.get(t as usize)) else { return con("void") };
        if nivel > 32 {
            return con("...");
        }
        let anonimo = |n: &str, c: &str| if n.is_empty() { format!("{c} {{...}}") } else { n.to_string() };
        match t {
            Tipo::Desconocido => con("?"),
            Tipo::Vacio => con("void"),
            Tipo::Base { nombre, .. } => con(nombre),
            Tipo::Puntero(x) | Tipo::Referencia(x) => {
                let signo = if matches!(t, Tipo::Puntero(_)) { '*' } else { '&' };
                let compuesto = x.and_then(|x| self.tipos.get(x as usize)).is_some_and(|x| matches!(x, Tipo::Funcion { .. } | Tipo::Arreglo { .. }));
                self.escribir(*x, if compuesto { format!("({signo}{dentro})") } else { format!("{signo}{dentro}") }, nivel + 1)
            }
            Tipo::Constante(x) | Tipo::Volatil(x) => {
                let q = if matches!(t, Tipo::Constante(_)) { "const" } else { "volatile" };
                let a_puntero = x.and_then(|x| self.tipos.get(x as usize)).is_some_and(|x| matches!(x, Tipo::Puntero(_)));
                if a_puntero {
                    self.escribir(*x, if dentro.is_empty() { q.into() } else { format!("{q} {dentro}") }, nivel + 1)
                } else {
                    format!("{q} {}", self.escribir(*x, dentro, nivel + 1))
                }
            }
            Tipo::Arreglo { elemento, dimensiones } => {
                let d: String = dimensiones.iter().map(|d| d.map_or("[]".into(), |d| format!("[{d}]"))).collect();
                self.escribir(*elemento, format!("{dentro}{d}"), nivel + 1)
            }
            Tipo::Agregado { nombre, clase, .. } => con(&anonimo(nombre, if *clase == ClaseAgregado::Union { "union" } else { "struct" })),
            Tipo::Enumeracion { nombre, .. } => con(&anonimo(nombre, "enum")),
            Tipo::Alias { nombre, .. } => con(nombre),
            Tipo::Funcion { retorno, parametros, variadica } => {
                let mut p: Vec<String> = parametros.iter().take(64).map(|p| self.escribir(*p, String::new(), nivel + 8)).collect();
                if *variadica {
                    p.push("...".into());
                }
                let p = if p.is_empty() { "void".into() } else { p.join(", ") };
                self.escribir(*retorno, format!("{dentro}({p})"), nivel + 1)
            }
        }
    }

    pub fn prototipo(&self, f: &FuncionDep) -> String {
        let mut p: Vec<String> = f.parametros.iter().map(|v| self.escribir(v.tipo, v.nombre.clone(), 0)).collect();
        if f.variadica {
            p.push("...".into());
        }
        let p = if p.is_empty() { "void".into() } else { p.join(", ") };
        self.escribir(f.retorno, format!("{}({p})", f.nombre), 0)
    }
}
