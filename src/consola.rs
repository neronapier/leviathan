//! Las órdenes de consola: todo lo que hace la ventana, para usarlo desde un terminal o desde otro programa.
//!
//! Con `--json`, por la salida estándar va un solo valor JSON y nada más; los avisos van siempre por la de errores.
use lev_paquetes::{Clave, Pega, clave::OpenSsl};
use std::io::IsTerminal;
use crate::analisis::*;
use crate::correcciones::{self, Correcciones};
use crate::gui::datos::{clave, leer_texto, Objetivo, Vista};
use crate::modelo::{parse_hex, Programa};
use crate::{bruto, consultar, exportar, ficha, ia, identificar, persistencia, verificar::*};
use clap::{Args, Parser, Subcommand, ValueEnum};
use lev_comun::grafo::{Clase, Grafo, NADA};
use serde_json::{json, Value};
use std::fmt::Write;
use std::path::{Path, PathBuf};

/// Leviathan: decompilador multiplataforma con evidencia graduada de equivalencia.
/// Sin argumentos, o con la ruta de un programa, abre la ventana.
#[derive(Parser)]
#[command(version = crate::VERSION, args_conflicts_with_subcommands = true, after_help = CODIGOS)]
pub struct Cli {
    #[command(subcommand)]
    pub orden: Option<Orden>,
    /// Programa que se abre en la ventana.
    pub archivo: Option<PathBuf>,
}
const CODIGOS: &str = "Códigos de salida:
  0  todo bien
  1  no se pudo leer o analizar el archivo, o escribir el resultado
  2  la orden está mal escrita
  3  se terminó, pero algún programa de los que contiene no se pudo decompilar
  4  lo que se pide no está en el programa, o no se puede hacer

El primer análisis se guarda en la carpeta de resultados (-o); las demás órdenes lo reabren sin repetirlo.

Ejemplos:
  leviathan decompilar tienda.exe -o salida
  leviathan listar funciones tienda.exe -o salida --filtro cobrar
  leviathan ver tienda.exe -o salida --funcion 0x401000 --ensamblador
  leviathan consultar tienda.exe -o salida --quien-llama cobrar
  leviathan corregir tienda.exe -o salida --funcion 0x401000 --nombre cobrar
  leviathan corregir tienda.jar -o salida --objeto a.b --nombre Cuenta
  leviathan proponer tienda.exe -o salida --todas --servidor ruta/llama-server --modelo modelo.gguf
  leviathan proponer tienda.exe -o salida --aceptar-todas --incluir campos";

#[derive(Subcommand)]
pub enum Orden {
    /// Muestra la ficha de cada archivo: formato, tipo, compilador, lenguaje y si es decompilable.
    Identificar {
        #[arg(required = true)]
        archivos: Vec<PathBuf>,
        /// Salida en JSON.
        #[arg(long)]
        json: bool,
    },
    /// Lista los motores de lenguaje disponibles.
    Motores {
        /// Salida en JSON.
        #[arg(long)]
        json: bool,
    },
    /// Decompila un programa o paquete con el motor adecuado; verifica las funciones nativas.
    /// Si ya se hizo con las mismas opciones, lo reabre sin repetirlo.
    Decompilar {
        #[command(flatten)]
        que: Que,
        /// Hacerlo todo de nuevo, sin usar lo guardado.
        #[arg(long)]
        repetir: bool,
        /// Escribir además, junto al C, las funciones en JSON, la evidencia en CSV y el grafo de llamadas en DOT; y en la
        /// carpeta de resultados, el grafo de todo lo que se sabe en JSON, DOT y GraphML.
        #[arg(long)]
        exportar: bool,
    },
    /// Lista lo que hay en el programa: funciones, archivos, cadenas, importaciones…
    Listar {
        que_cosas: Cosas,
        #[command(flatten)]
        que: Que,
        /// Solo lo que contiene este texto en su nombre o en su dirección.
        #[arg(long, value_name = "TEXTO")]
        filtro: Option<String>,
        /// Solo las funciones con este nivel de evidencia.
        #[arg(long)]
        nivel: Option<NivelPedido>,
        /// Solo de este programa, si el archivo contiene varios.
        #[arg(long, value_name = "NOMBRE")]
        programa: Option<String>,
        /// Resultados que se muestran como mucho.
        #[arg(long, value_name = "N")]
        tope: Option<usize>,
    },
    /// Muestra el código de una función o de un archivo recuperado, con los nombres y comentarios que se le hayan puesto.
    #[command(group = clap::ArgGroup::new("algo").required(true))]
    Ver {
        #[command(flatten)]
        que: Que,
        /// Función, por su nombre, su dirección (0x401000) o su identidad.
        #[arg(long, group = "algo")]
        funcion: Option<String>,
        /// Archivo recuperado: su ruta, o el final de ella.
        #[arg(long, group = "algo", value_name = "RUTA")]
        fuente: Option<String>,
        /// Las instrucciones, además del C.
        #[arg(long, requires = "funcion")]
        ensamblador: bool,
        /// Solo de este programa, si el archivo contiene varios.
        #[arg(long, value_name = "NOMBRE")]
        programa: Option<String>,
    },
    /// Busca un texto en todo el código recuperado, sin distinguir mayúsculas.
    Buscar {
        texto: String,
        #[command(flatten)]
        que: Que,
        /// Solo de este programa, si el archivo contiene varios.
        #[arg(long, value_name = "NOMBRE")]
        programa: Option<String>,
        /// Resultados que se muestran como mucho.
        #[arg(long, value_name = "N", default_value_t = 1000)]
        tope: usize,
    },
    /// Corrige un nombre, una firma o un tipo, o comenta una dirección, y repite solo lo que depende de ello. Sin
    /// correcciones, muestra las que hay. Se usan las mismas opciones con las que se decompiló.
    Corregir {
        #[command(flatten)]
        que: Que,
        #[command(flatten)]
        cambio: Box<Cambio>,
    },
    /// Pide a una IA local nombres y resúmenes para un programa nativo, o responde a los que propuso. Lo que propone no cambia
    /// nada hasta que se acepta. Sin pedir ni responder, muestra las propuestas que esperan. Nada sale del equipo.
    Proponer {
        #[command(flatten)]
        que: Que,
        #[command(flatten)]
        ia: Box<Ia>,
    },
    /// Pregunta por lo que se sabe del programa: quién llama, quién usa, cómo se llega. Sin pregunta, un resumen.
    /// Si no está analizado con las mismas opciones, se analiza antes.
    Consultar {
        #[command(flatten)]
        que: Que,
        #[command(flatten)]
        pregunta: consultar::Pregunta,
    },
    /// Guarda un programa con las correcciones y comentarios que tenga: si es nativo, en un archivo .c, .json, .csv o .dot
    /// según la extensión; si no, su código en una carpeta. Con «--proyecto», copia el proyecto reconstruido a una carpeta.
    /// El grafo se guarda con «consultar --exportar».
    Exportar {
        #[command(flatten)]
        que: Que,
        /// Archivo que se escribe, o carpeta donde se copia.
        destino: PathBuf,
        /// El proyecto reconstruido, no un programa suelto.
        #[arg(long, conflicts_with = "programa")]
        proyecto: bool,
        /// El programa que se guarda, si el archivo contiene varios.
        #[arg(long, value_name = "NOMBRE")]
        programa: Option<String>,
    },
}
#[derive(Clone, Copy, ValueEnum, PartialEq)]
pub enum Cosas { Programas, Funciones, Archivos, Tipos, Importaciones, Cadenas, Secciones, Conclusiones, Correcciones, Notas }
#[derive(Clone, Copy, ValueEnum, PartialEq)]
pub enum NivelPedido { N0, N1, N2, N3, Incorrecta }

#[derive(Args)]
pub struct Cambio {
    /// Función, por su nombre o su dirección (0x401000).
    #[arg(long, group = "objeto_")]
    funcion: Option<String>,
    /// Dato, por su nombre o su dirección.
    #[arg(long, group = "objeto_")]
    dato: Option<String>,
    /// Estructura recuperada, por su nombre.
    #[arg(long, group = "objeto_")]
    tipo: Option<String>,
    /// Clase, función, campo o dato de un programa que no es nativo (Java, .NET, Python, Lua, JavaScript, WebAssembly), por
    /// su nombre o por la identidad que dan «listar» y «consultar».
    #[arg(long, group = "objeto_", requires = "nombre")]
    objeto: Option<String>,
    /// Variable o parámetro de la función que diga «--funcion».
    #[arg(long, requires = "funcion", requires = "nombre", conflicts_with_all = ["firma", "campo"])]
    variable: Option<String>,
    /// Campo de la estructura, por su desplazamiento (0x10).
    #[arg(long, requires = "tipo", value_parser = bruto::direccion)]
    campo: Option<u64>,
    /// Nombre nuevo; vacío, el que tenía.
    #[arg(long, requires = "objeto_")]
    nombre: Option<String>,
    /// Define una estructura, o la cambia si ya existe: «struct cuenta { int id; char nombre[24]; struct cuenta *otra; }».
    /// Para usarla, ponla después en una firma o en un dato.
    #[arg(long, group = "objeto_", conflicts_with = "nombre")]
    definir: Option<String>,
    /// Quita una estructura definida con «--definir».
    #[arg(long, group = "objeto_", conflicts_with = "nombre")]
    quitar: Option<String>,
    /// Lo que hay en el dato: «struct cuenta», o «struct cuenta *» si apunta a una; vacío, lo que se deduzca.
    #[arg(long, requires = "dato", value_name = "TIPO")]
    es: Option<String>,
    /// Prototipo de C, como «int suma(struct cuenta *c, uint64_t n)»; vacío, el deducido.
    #[arg(long, requires = "funcion")]
    firma: Option<String>,
    /// Dirección de una instrucción de un programa nativo, para comentarla.
    #[arg(long, group = "objeto_", requires = "texto", conflicts_with = "nombre", value_name = "DIRECCION", value_parser = bruto::direccion)]
    comentar: Option<u64>,
    /// El comentario; vacío, lo borra.
    #[arg(long, requires = "comentar")]
    texto: Option<String>,
}
impl Cambio {
    fn nada(&self) -> bool {
        self.nombre.is_none() && self.firma.is_none() && self.definir.is_none() && self.quitar.is_none() && self.es.is_none() && self.comentar.is_none()
    }
}

#[derive(Args)]
pub struct Ia {
    /// Función para la que se pide, por su nombre o su dirección. Se puede repetir.
    #[arg(long, group = "hace")]
    funcion: Vec<String>,
    /// Pedir para todas las funciones sin nombre.
    #[arg(long, group = "hace")]
    todas: bool,
    /// Funciones por las que se pregunta como mucho.
    #[arg(long, value_name = "N", requires = "todas")]
    tope: Option<usize>,
    /// El programa llama-server, de llama.cpp, que lleva el modelo. Se arranca para esto y se cierra al acabar. También en la variable LEVIATHAN_SERVIDOR.
    #[arg(long, value_name = "PROGRAMA")]
    servidor: Option<PathBuf>,
    /// El modelo: un archivo GGUF de los que lleve ese llama-server. También en la variable LEVIATHAN_MODELO.
    #[arg(long, value_name = "ARCHIVO")]
    modelo: Option<PathBuf>,
    /// En su lugar, un llama-server ya abierto en este equipo, como http://127.0.0.1:8080. No se admiten otros equipos.
    #[arg(long, value_name = "DIRECCION", conflicts_with_all = ["servidor", "modelo", "cpu"])]
    direccion: Option<String>,
    /// Cuál de los modelos del que está abierto, si tiene varios.
    #[arg(long, value_name = "NOMBRE", requires = "direccion")]
    nombre_modelo: Option<String>,
    /// Usar el procesador aunque haya tarjeta gráfica.
    #[arg(long)]
    cpu: bool,
    /// Idioma de los nombres. Los motivos y los resúmenes van en español.
    #[arg(long, value_enum, default_value = "ingles")]
    nombres_en: ia::Idioma,
    /// Cuánto razona antes de contestar: «segun» es medio para una función y poco para muchas. Con medio tarda más del doble y apenas acierta más.
    #[arg(long, value_enum, default_value = "segun")]
    razona: ia::Razona,
    /// Acepta esta propuesta, por la identidad con que se muestra. Se puede repetir.
    #[arg(long, group = "hace", value_name = "PROPUESTA")]
    aceptar: Vec<String>,
    /// Acepta los resúmenes y los nombres de variables que esperan. Lo demás, de una en una o con «--incluir».
    #[arg(long, group = "hace")]
    aceptar_todas: bool,
    /// Con «--aceptar-todas», acepta también estos nombres. Se leen desde otras funciones: uno malo engaña en todas.
    #[arg(long, value_enum, value_delimiter = ',', requires = "aceptar_todas")]
    incluir: Vec<ia::Clase>,
    /// Rechaza esta propuesta. No se vuelve a proponer. Se puede repetir.
    #[arg(long, group = "hace", value_name = "PROPUESTA")]
    rechazar: Vec<String>,
    /// Rechaza todas las que esperan.
    #[arg(long, group = "hace")]
    rechazar_todas: bool,
    /// Solo de este programa, si el archivo contiene varios.
    #[arg(long, value_name = "NOMBRE")]
    programa: Option<String>,
}

#[derive(Args)]
pub struct Que {
    archivo: PathBuf,
    /// Carpeta de resultados.
    #[arg(short = 'o', long, default_value = "resultados")]
    salida: PathBuf,
    /// Entradas de prueba por función.
    #[arg(long, default_value_t = 200)]
    entradas: usize,
    /// Reescribir las divisiones por constante, las MBA y otros modismos del compilador (tarda más).
    #[arg(long)]
    modismos: bool,
    /// No intentar demostrar cada función (nivel N3).
    #[arg(long)]
    sin_demostrar: bool,
    /// Código máquina sin formato (firmware, volcados): x86-64, x86, arm64, riscv64, riscv32, arm32, thumb, mips32, mips32el,
    /// mips64, mips64el, ppc32, ppc64, ppc64le, sparc32, sparc64 o m68k.
    #[arg(long, value_name = "PROCESADOR")]
    bruto: Option<bruto::Maquina>,
    /// Dirección del primer byte, en hexadecimal.
    #[arg(long, value_parser = bruto::direccion, default_value = "0", requires = "bruto")]
    base: u64,
    /// Dirección donde empieza la ejecución; si falta, la del primer byte.
    #[arg(long, value_parser = bruto::direccion, requires = "bruto")]
    entrada: Option<u64>,
    /// Dar la clave de lo que esté cifrado (ZIP, 7-Zip, openssl enc, Unreal, Godot, Cocos): se pide sin mostrarla o, si la
    /// entrada no es un terminal, se lee su primera línea. También vale la variable LEVIATHAN_CLAVE. No se guarda.
    #[arg(long)]
    clave: bool,
    /// Con qué se cifró con «openssl enc», si no fue con lo habitual: p. ej. "aes-256-ctr -pbkdf2 -iter 20000 -md sha512".
    #[arg(long, value_name = "OPCIONES", allow_hyphen_values = true)]
    openssl: Option<OpenSsl>,
    /// Salida en JSON.
    #[arg(long)]
    json: bool,
    /// La entrada solo se puede leer una vez, y una orden puede abrir el programa varias.
    #[arg(skip)]
    leida: std::cell::OnceCell<Option<Clave>>,
}
const COMO: &str = "La clave se da con «--clave», que la pide sin mostrarla, o en la variable LEVIATHAN_CLAVE";
const VARIABLE: &str = "LEVIATHAN_CLAVE";
/// La clave, sin eco. `None` si no se escribe nada.
fn pedir_clave(que: &str) -> Result<Option<Clave>, Fin> {
    use std::io::{BufRead, IsTerminal, Read};
    let t = if std::io::stdin().is_terminal() {
        rpassword::prompt_password(format!("{que} (no se ve al escribirla ni se guarda): ")).map_err(|e| Fin { codigo: 1, mensaje: format!("no se pudo pedir la clave: {e}") })?
    } else {
        // Con sitio de sobra, para que al crecer no deje copias.
        let mut b = zeroize::Zeroizing::new(Vec::with_capacity(1 << 16));
        std::io::stdin().lock().take(1 << 16).read_until(b'\n', &mut b)?;
        while b.last().is_some_and(|c| matches!(c, b'\n' | b'\r')) { b.pop(); }
        String::from_utf8(std::mem::take(&mut *b)).map_err(|e| { drop(zeroize::Zeroizing::new(e.into_bytes())); Fin { codigo: 2, mensaje: "la clave de la entrada estándar tiene que ser texto en UTF-8".into() } })?
    };
    Ok(Clave::nueva(t))
}
impl Que {
    fn clave(&self) -> Result<Option<Clave>, Fin> {
        if let Some(c) = self.leida.get() { return Ok(c.clone()) }
        let c = match std::env::var(VARIABLE).ok().and_then(Clave::nueva) {
            Some(c) => Some(c),
            None if self.clave => Some(pedir_clave("Clave")?.ok_or(Fin { codigo: 2, mensaje: "no se ha dado ninguna clave".into() })?),
            None => None,
        };
        Ok(self.leida.get_or_init(|| c.map(|c| c.con_openssl(self.openssl))).clone())
    }
    fn opciones(&self) -> Opciones {
        Opciones { entradas: self.entradas, saturar: self.modismos, demostrar: !self.sin_demostrar, bruto: self.bruto.map(|maquina| bruto::Bruto { maquina, base: self.base, entrada: self.entrada.unwrap_or(self.base) }), ..Default::default() }
    }
    fn abrir(&self, repetir: bool) -> Result<persistencia::Abierto, Fin> {
        let ini = std::time::Instant::now();
        let con = |clave: Option<Clave>| persistencia::abrir(&self.archivo, &self.salida, &Opciones { clave, ..self.opciones() }, repetir, &Control::default());
        let clave = self.clave()?;
        let falta = |e: &anyhow::Error| e.downcast_ref::<Cerrado>().is_some_and(|c| c.pega == Pega::Falta);
        let a = match con(clave) {
            // Quien está delante la puede escribir en el momento.
            Err(e) if falta(&e) && !self.json && std::io::stdin().is_terminal() && std::io::stderr().is_terminal() => {
                eprintln!("{}", limpio(&format!("{e:#}")));
                match pedir_clave("Clave, o Intro para dejarlo")? { Some(c) => con(Some(c.con_openssl(self.openssl)))?, None => return Err(e.into()) }
            }
            Err(e) if e.is::<Cerrado>() => return Err(Fin { codigo: 1, mensaje: format!("{e:#}. {COMO}") }),
            r => r?,
        };
        match a.pega {
            Some(Pega::Falta) => eprintln!("aviso: hay partes cifradas sin abrir. {COMO}"),
            Some(_) => eprintln!("aviso: con esa clave quedan partes cifradas sin abrir"),
            None => {}
        }
        a.avisos.iter().for_each(|x| eprintln!("aviso: {}", limpio(x)));
        let t = ini.elapsed().as_secs_f32();
        if a.guardado { eprintln!("Análisis guardado, reabierto en {t:.2} s") } else { eprintln!("Análisis terminado en {t:.2} s: {} funciones calculadas", a.calculadas) }
        Ok(a)
    }
    /// Los programas de dentro, como los muestra la ventana.
    fn vistas(&self, programa: Option<&str>) -> Result<Vec<Vista>, Fin> {
        let mut v: Vec<Vista> = self.abrir(false)?.docs.into_iter().map(Vista::nueva).collect();
        if let Some(n) = programa {
            let hay: Vec<String> = v.iter().map(|v| v.doc.nombre.clone()).collect();
            v.retain(|v| v.proyecto().is_some() || v.doc.nombre == n || v.doc.nombre.ends_with(&format!("/{n}")));
            if v.iter().all(|v| v.proyecto().is_some()) { return Err(no_esta(format!("No hay ningún programa {n}. Están: {}.", hay.join(", ")))) }
        }
        Ok(v)
    }
}

/// Cómo acaba una orden que no ha ido bien.
#[derive(Debug)]
pub struct Fin { pub codigo: u8, pub mensaje: String }
impl From<anyhow::Error> for Fin {
    fn from(e: anyhow::Error) -> Self { Fin { codigo: 1, mensaje: format!("{e:#}") } }
}
impl From<std::io::Error> for Fin {
    fn from(e: std::io::Error) -> Self { Fin { codigo: 1, mensaje: e.to_string() } }
}
fn no_esta(m: impl Into<String>) -> Fin { Fin { codigo: 4, mensaje: m.into() } }

/// Lo que se muestra de una orden, en las dos formas, y con qué código acaba.
struct Dicho { texto: String, json: Value, codigo: u8 }
fn dicho(texto: String, json: Value) -> Result<Dicho, Fin> { Ok(Dicho { texto, json, codigo: 0 }) }

/// Sin órdenes para el terminal: lo que se muestra viene del programa que se analiza.
fn limpio(t: &str) -> String {
    t.chars().map(|c| if c.is_control() && c != '\n' && c != '\t' { '\u{fffd}' } else { c }).collect()
}
/// Escribe y termina en paz si al otro lado ya no hay quien lea (`| head`).
fn escribir(t: &str) {
    let mut o = std::io::stdout().lock();
    let _ = std::io::Write::write_all(&mut o, t.as_bytes()).and_then(|()| std::io::Write::flush(&mut o));
}

/// Ejecuta una orden y devuelve el código de salida.
pub fn ejecutar(o: Orden) -> u8 {
    let json = match &o {
        Orden::Identificar { json, .. } | Orden::Motores { json } => *json,
        Orden::Decompilar { que, .. } | Orden::Listar { que, .. } | Orden::Ver { que, .. } | Orden::Buscar { que, .. } | Orden::Corregir { que, .. } | Orden::Consultar { que, .. } | Orden::Proponer { que, .. } | Orden::Exportar { que, .. } => que.json,
    };
    // Los fallos internos los recoge cada motor y los dice en su sitio.
    if std::env::var_os("RUST_BACKTRACE").is_none() { std::panic::set_hook(Box::new(|_| {})) }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| hacer(o))).unwrap_or_else(|e| {
        let m = e.downcast_ref::<String>().map(String::as_str).or_else(|| e.downcast_ref::<&str>().copied()).unwrap_or("sin detalle");
        Err(Fin { codigo: 1, mensaje: format!("fallo interno, no del archivo: {m}") })
    });
    match r {
        Ok(d) => {
            escribir(&if json { format!("{}\n", serde_json::to_string_pretty(&d.json).unwrap_or_default()) } else { limpio(&d.texto) });
            d.codigo
        }
        Err(f) => {
            if json { escribir(&format!("{}\n", json!({ "error": f.mensaje, "codigo": f.codigo }))) }
            eprintln!("error: {}", limpio(&f.mensaje));
            f.codigo
        }
    }
}

fn hacer(o: Orden) -> Result<Dicho, Fin> {
    match o {
        Orden::Motores { .. } => motores(),
        Orden::Identificar { archivos, .. } => identificar_(&archivos),
        Orden::Decompilar { que, repetir, exportar } => decompilar(&que, repetir, exportar),
        Orden::Listar { que_cosas, que, filtro, nivel, programa, tope } => listar(&que, que_cosas, filtro.as_deref(), nivel, programa.as_deref(), tope.unwrap_or(usize::MAX)),
        Orden::Ver { que, funcion, fuente, ensamblador, programa } => ver(&que, funcion.as_deref(), fuente.as_deref(), ensamblador, programa.as_deref()),
        Orden::Buscar { texto, que, programa, tope } => buscar(&que, &texto, programa.as_deref(), tope),
        Orden::Corregir { que, cambio } => corregir(&que, &cambio),
        Orden::Proponer { que, ia } => proponer(&que, &ia),
        Orden::Consultar { que, pregunta } => {
            let a = que.abrir(false)?;
            let g = a.grafo().ok_or_else(|| no_esta("No se recuperó ningún programa: no hay nada que consultar."))?;
            let r = consultar::consultar(g, &pregunta).map_err(no_esta)?;
            let mut v = r.nodos.clone();
            v.dedup();
            // Una respuesta es un puñado; el grafo entero se guarda con «--exportar».
            let nodos: Vec<Value> = if v.len() == g.nodos.len() { vec![] } else { v.iter().map(|n| de_nodo(g, *n)).collect() };
            dicho(r.texto.clone(), json!({ "respuesta": r.texto, "nodos": nodos }))
        }
        Orden::Exportar { que, destino, proyecto, programa } => {
            let vs = que.vistas(programa.as_deref())?;
            if proyecto {
                let v = vs.iter().find(|v| v.proyecto().is_some()).ok_or_else(|| no_esta("No se pudo reconstruir ningún proyecto."))?;
                std::fs::create_dir_all(&destino)?;
                let d = crate::gui::copiar_nueva(&v.doc.dir, &destino, "proyecto").map_err(|e| Fin { codigo: 1, mensaje: format!("no se pudo exportar a {}: {e}", destino.display()) })?;
                return dicho(format!("Proyecto exportado a {}\n", d.display()), json!({ "exportado": d }));
            }
            let ns: Vec<&Vista> = vs.iter().filter(|v| v.programa().is_some() || matches!(v.doc.contenido, Contenido::Fuentes(_))).collect();
            let v = match ns[..] {
                [v] => v,
                [] => return Err(no_esta("No hay ningún programa con código que exportar.")),
                _ => return Err(no_esta(format!("Hay varios programas; di cuál con «--programa»: {}.", ns.iter().map(|v| &v.doc.nombre[..]).collect::<Vec<_>>().join(", ")))),
            };
            if let Some((de, nombre)) = v.carpeta_exportable() {
                std::fs::create_dir_all(&destino)?;
                let d = crate::gui::copiar_nueva(&de, &destino, &nombre).map_err(|e| Fin { codigo: 1, mensaje: format!("no se pudo exportar a {}: {e}", destino.display()) })?;
                return dicho(format!("{} exportado a {}\n", v.doc.nombre, d.display()), json!({ "exportado": d }));
            }
            let ext = destino.extension().and_then(|e| e.to_str()).unwrap_or("").to_lowercase();
            if ext != "c" && !exportar::FORMATOS.iter().any(|f| f.0 == ext) { return Err(no_esta("La extensión del archivo dice el formato: .c, .json, .csv o .dot.")) }
            persistencia::escribir_entero(&destino, v.exportar_como(&ext).as_bytes())?;
            dicho(format!("{} exportado a {}\n", v.doc.nombre, destino.display()), json!({ "exportado": destino }))
        }
    }
}

fn motores() -> Result<Dicho, Fin> {
    let mut t = format!("{:<20} código máquina -> C, con verificación\n", "lev-nucleo");
    for m in crate::motores::MOTORES { let _ = writeln!(t, "{:<20} {} -> {}", m.nombre, m.lenguaje, m.salida); }
    let p = &*crate::motores::PLUGINS;
    let _ = writeln!(t, "\nPlugins en {}: {}", p.carpeta.display(), p.motores.len());
    for m in &p.motores { let _ = writeln!(t, "{:<20} {} -> {}", m.nombre, m.lenguaje, m.salida); }
    for (r, e) in &p.rechazados { let _ = writeln!(t, "  rechazado {}: {e}", r.display()); }
    let uno = |m: &crate::motores::Motor, plugin: bool| json!({ "nombre": m.nombre, "lenguaje": m.lenguaje, "salida": m.salida, "plugin": plugin, "verifica": false });
    let v: Vec<Value> = std::iter::once(json!({ "nombre": "lev-nucleo", "lenguaje": "código máquina", "salida": "C", "plugin": false, "verifica": true }))
        .chain(crate::motores::MOTORES.iter().map(|m| uno(m, false))).chain(p.motores.iter().map(|m| uno(m, true))).collect();
    dicho(t, json!({ "motores": v, "plugins": p.carpeta, "rechazados": p.rechazados.iter().map(|(r, e)| json!({ "archivo": r, "motivo": e.to_string() })).collect::<Vec<_>>() }))
}

fn identificar_(archivos: &[PathBuf]) -> Result<Dicho, Fin> {
    let (mut t, mut v, mut mal) = (String::new(), vec![], 0);
    for a in archivos {
        let _ = writeln!(t, "{}", a.display());
        // Los contenedores de Unreal pueden ocupar más que la memoria y se entienden con los de al lado.
        if let Some(c) = lev_juegos::unreal::suelto::reconocer(a) {
            let f = ficha::de_contenedor(c);
            let _ = writeln!(t, "{f}\n");
            v.push(json!({ "archivo": a, "bytes": std::fs::metadata(a).map_or(0, |m| m.len()), "clase": identificar::Clase::Desconocido, "ficha": f }));
            continue;
        }
        let r = if a.is_dir() { Err("es una carpeta: se abre entera con «decompilar»".to_string()) } else { persistencia::admite(a).map_err(|e| format!("{e:#}")).and_then(|()| std::fs::read(a).map_err(|e| format!("no se pudo leer: {e}"))) };
        match r.and_then(|b| std::panic::catch_unwind(|| (ficha::analizar(&b), identificar::identificar_bytes(&b).clase, b.len())).map_err(|_| "fallo interno al identificarlo".into())) {
            Ok((f, clase, n)) => {
                let _ = writeln!(t, "{f}\n");
                v.push(json!({ "archivo": a, "bytes": n, "clase": clase, "ficha": f }));
            }
            Err(e) => {
                mal += 1;
                eprintln!("error: {}: {e}", limpio(&a.display().to_string()));
                let _ = writeln!(t, "  {e}\n");
                v.push(json!({ "archivo": a, "error": e }));
            }
        }
    }
    Ok(Dicho { texto: t, json: json!(v), codigo: (mal > 0) as u8 })
}

fn cuentas(v: &[Informe]) -> [usize; 5] {
    let n = |x: Nivel| v.iter().filter(|r| r.nivel == x && !r.diverge).count();
    [n(Nivel::N3), n(Nivel::N2), n(Nivel::N1), n(Nivel::N0), v.iter().filter(|r| r.diverge).count()]
}
fn resumir(inf: Option<&[Informe]>, aviso: Option<&str>, dir: &Path) -> String {
    let mut t = String::new();
    if let Some(a) = aviso { let _ = writeln!(t, "  aviso: {a}"); }
    if let Some(v) = inf {
        let [n3, n2, n1, n0, mal] = cuentas(v);
        let _ = writeln!(t, "  {} funciones | N3: {n3} | N2: {n2} | N1: {n1} | N0: {n0} | incorrectas detectadas: {mal}", v.len());
    } else {
        t.push_str("  sin verificar\n");
    }
    let _ = writeln!(t, "  resultados en {}", dir.display());
    t
}
/// Las primeras notas; todas están en «listar notas».
fn notas(v: &[String]) -> String {
    let mut t: String = v.iter().take(12).map(|n| format!("  nota: {n}\n")).collect();
    if v.len() > 12 { let _ = writeln!(t, "  … y {} notas más, con «listar notas»", v.len() - 12); }
    t
}
fn resumen(d: &Documento) -> Value {
    let mut r = json!({ "nombre": d.nombre, "carpeta": d.dir, "ficha": d.ficha });
    let x = match &d.contenido {
        Contenido::Nativo { informes, aviso, programa } => json!({ "clase": "nativo", "funciones": programa.funciones.len(), "aviso": aviso, "niveles": informes.as_deref().map(|v| { let [n3, n2, n1, n0, mal] = cuentas(v); json!({ "N3": n3, "N2": n2, "N1": n1, "N0": n0, "incorrectas": mal }) }) }),
        Contenido::Fuentes(s) => json!({ "clase": "gestionado", "lenguaje": s.lenguaje, "archivos": s.archivos, "notas": s.notas, "verificado": false, "sin_aplicar": s.rechazos.iter().map(|(i, e)| json!({ "id": i, "motivo": e })).collect::<Vec<_>>() }),
        Contenido::Recursos(v) => json!({ "clase": "recursos", "recursos": v.len(), "notas": v.iter().flat_map(|r| r.notas.iter().map(move |n| format!("{}: {n}", r.ruta))).collect::<Vec<_>>() }),
        Contenido::Proyecto { proyecto: p, .. } => json!({ "clase": "proyecto", "modulos": p.modulos.len(), "archivos": p.archivos.len(), "notas": p.notas }),
        Contenido::Fallo(e) => json!({ "clase": "fallo", "error": e }),
    };
    if let (Some(r), Value::Object(x)) = (r.as_object_mut(), x) { r.extend(x) }
    r
}

fn decompilar(que: &Que, repetir: bool, exportar: bool) -> Result<Dicho, Fin> {
    let a = que.abrir(repetir)?;
    let (mut t, mut fallos, mut programas) = (String::new(), 0, 0);
    for d in &a.docs {
        if let Contenido::Proyecto { proyecto: p, .. } = &d.contenido {
            let _ = writeln!(t, "Proyecto reconstruido: {} módulos, {} archivos en {}", p.modulos.len(), p.archivos.len(), d.dir.display());
            t += &notas(&p.notas);
            continue;
        }
        programas += 1;
        let _ = writeln!(t, "{}\n{}", d.nombre, d.ficha);
        match &d.contenido {
            Contenido::Nativo { informes, aviso, programa } => {
                t += &resumir(informes.as_deref(), aviso.as_deref(), &d.dir);
                for (e, _) in exportar::FORMATOS.iter().filter(|_| exportar) {
                    if let Some(x) = exportar::generar(e, &d.nombre, programa, informes.as_deref().unwrap_or_default(), &|f| f.id.clone()) { std::fs::write(d.dir.join(format!("programa.{e}")), x)?; }
                }
            }
            Contenido::Fuentes(s) => {
                let _ = writeln!(t, "  {}: {} archivos en {} (sin verificar)", s.lenguaje, s.archivos, d.dir.join("fuentes").display());
                t += &notas(&s.notas);
            }
            Contenido::Recursos(v) => {
                let abiertos: usize = v.iter().map(|r| r.abiertos.len()).sum();
                let _ = writeln!(t, "  {} recursos, {abiertos} archivos en formatos abiertos, en {}", v.len(), d.dir.display());
                t += &notas(&v.iter().flat_map(|r| r.notas.iter().map(move |n| format!("{}: {n}", r.ruta))).collect::<Vec<_>>());
            }
            Contenido::Fallo(e) => {
                fallos += 1;
                let _ = writeln!(t, "  no se pudo decompilar: {e}");
                eprintln!("error: {}: {}", limpio(&d.nombre), limpio(e));
            }
            Contenido::Proyecto { .. } => {}
        }
        t.push('\n');
    }
    if let Some(g) = a.grafo().filter(|_| exportar) {
        for f in lev_comun::grafo::Formato::TODOS { std::fs::write(que.salida.join(format!("grafo.{}", f.extension())), lev_comun::grafo::exportar(g, f))? }
    }
    if fallos > 0 { let _ = writeln!(t, "{fallos} de {programas} programas no se pudieron decompilar."); }
    let json = json!({ "guardado": a.guardado, "salida": que.salida, "documentos": a.docs.iter().map(resumen).collect::<Vec<_>>(), "fallos": fallos });
    Ok(Dicho { texto: t, json, codigo: if fallos > 0 { 3 } else { 0 } })
}

fn grafo(vs: &[Vista]) -> Option<(&Grafo, &[PathBuf], &[u32])> {
    vs.iter().find_map(|v| if let Contenido::Proyecto { grafo, programas, .. } = &v.doc.contenido { Some((&**grafo, &programas[..], &v.programas[..])) } else { None })
}
fn de_nodo(g: &Grafo, n: u32) -> Value {
    let x = &g.nodos[n as usize];
    let mut r = json!({ "id": g.id(n), "clase": x.clase.clave(), "nombre": x.nombre });
    if x.archivo != NADA { r["archivo"] = json!(g.nodos[x.archivo as usize].nombre); if x.linea > 0 { r["linea"] = json!(x.linea) } }
    r
}
/// Cómo se llama un archivo recuperado, sin la carpeta de resultados.
fn corta(v: &Vista, p: &Path) -> String {
    p.strip_prefix(v.doc.dir.join("fuentes")).or_else(|_| p.strip_prefix(&v.doc.dir)).unwrap_or(p).to_string_lossy().replace('\\', "/")
}

fn listar(que: &Que, cosas: Cosas, filtro: Option<&str>, nivel: Option<NivelPedido>, programa: Option<&str>, tope: usize) -> Result<Dicho, Fin> {
    let vs = que.vistas(programa)?;
    if cosas == Cosas::Correcciones { return mostrar_correcciones(que, &vs) }
    if nivel.is_some() && cosas != Cosas::Funciones { return Err(no_esta("«--nivel» es de las funciones de un programa nativo.")) }
    // Cada fila: programa, lo que se ve y lo que va en JSON.
    let mut filas: Vec<(&str, String, Value)> = vec![];
    let g = grafo(&vs);
    for v in &vs {
        let de = &v.doc.nombre[..];
        let mut pon = |t: String, j: Value| filas.push((de, t, j));
        match cosas {
            Cosas::Programas => {
                let x = match &v.doc.contenido { Contenido::Nativo { programa, .. } => format!("{} funciones", programa.funciones.len()), Contenido::Fallo(e) => format!("no se pudo decompilar: {e}"), _ => format!("{} archivos", v.archivos.len()) };
                pon(format!("{de} · {} · {x}", v.doc.ficha.lenguaje), resumen(&v.doc));
            }
            Cosas::Funciones if v.programa().is_some() => {
                let Some(p) = v.programa() else { continue };
                for (i, f) in p.funciones.iter().enumerate() {
                    let c = v.cat(i);
                    let inf = v.informe(i);
                    if nivel.is_some_and(|n| match (n, inf) {
                        (NivelPedido::Incorrecta, Some(i)) => !i.diverge,
                        (n, Some(i)) => i.diverge || i.nivel != match n { NivelPedido::N0 => Nivel::N0, NivelPedido::N1 => Nivel::N1, NivelPedido::N2 => Nivel::N2, _ => Nivel::N3 },
                        (_, None) => true,
                    }) { continue }
                    pon(format!("{:>#12x} {:>7} {:<13} {}", f.dir, f.tam, c.nombre(), v.nombre(f)), json!({ "nombre": v.nombre(f), "direccion": clave(f.dir), "tamano": f.tam, "nivel": inf.map(|i| i.nivel), "incorrecta": inf.is_some_and(|i| i.diverge), "error": f.error }));
                }
            }
            Cosas::Importaciones if v.programa().is_some() => for s in &v.importaciones { pon(format!("{:>12} {}", format!("0x{}", s.dato), s.texto), json!({ "nombre": s.texto, "direccion": format!("0x{}", s.dato) })) },
            Cosas::Cadenas if v.programa().is_some() => for c in v.programa().into_iter().flat_map(|p| &p.cadenas) { pon(format!("{:>#12x} {}", c.dir, c.texto.escape_debug()), json!({ "direccion": clave(c.dir), "texto": c.texto, "usos": c.usos })) },
            Cosas::Secciones => for b in v.programa().into_iter().flat_map(|p| &p.bloques) { pon(format!("{:>#12x} {:>10} r{}{} {}", b.inicio, b.tam, if b.w { 'w' } else { '-' }, if b.x { 'x' } else { '-' }, b.nombre), json!({ "nombre": b.nombre, "direccion": clave(b.inicio), "tamano": b.tam, "escribible": b.w, "ejecutable": b.x })) },
            Cosas::Tipos if v.programa().is_some() => for t in v.programa().into_iter().flat_map(|p| &p.tipos) { pon(t.nombre.clone(), json!({ "nombre": t.nombre, "definicion": v.programa().map(|p| correcciones::definicion(t, &p.tipos)) })) },
            Cosas::Archivos => for a in &v.archivos { pon(corta(v, a), json!({ "archivo": corta(v, a), "ruta": a })) },
            Cosas::Notas => for n in resumen(&v.doc)["notas"].as_array().into_iter().flatten().filter_map(Value::as_str) { pon(n.into(), json!({ "nota": n })) },
            Cosas::Conclusiones => for c in v.proyecto().into_iter().flat_map(|p| &p.conclusiones) {
                let mut t = format!("{}: {}", c.certeza.texto(), c.texto);
                for e in &c.evidencia { let _ = write!(t, "\n      {}{}", e.que, e.donde.filter(|d| *d != 0).map_or(String::new(), |d| format!(" · {}", clave(d)))); }
                pon(t, json!({ "certeza": c.certeza.texto(), "texto": c.texto, "sujeto": c.sujeto, "evidencia": c.evidencia }));
            },
            // De los que no son nativos lo sabe el grafo.
            Cosas::Funciones | Cosas::Importaciones | Cosas::Cadenas | Cosas::Tipos => {
                let Some((g, dirs, nodos)) = g else { continue };
                let Some(p) = dirs.iter().position(|d| *d == v.doc.dir).and_then(|k| nodos.get(k)) else { continue };
                for (n, x) in g.nodos.iter().enumerate().filter(|x| x.1.programa == *p) {
                    if match cosas { Cosas::Funciones => x.clase != Clase::Funcion, Cosas::Importaciones => x.clase != Clase::Importacion, Cosas::Cadenas => x.clase != Clase::Cadena, _ => !matches!(x.clase, Clase::Clase | Clase::Tipo) } { continue }
                    if nivel.is_some() { continue }
                    let donde = if x.archivo != NADA { format!(" · {}:{}", g.nodos[x.archivo as usize].nombre, x.linea) } else { String::new() };
                    pon(format!("{}{donde}", x.nombre.escape_debug()), de_nodo(g, n as u32));
                }
            }
            Cosas::Correcciones => {}
        }
    }
    if let Some(f) = filtro.map(str::to_lowercase) { filas.retain(|x| x.1.to_lowercase().contains(&f)) }
    let (total, varios) = (filas.len(), vs.iter().filter(|v| v.proyecto().is_none()).count() > 1 && cosas != Cosas::Programas);
    let (mut t, mut antes) = (String::new(), "");
    for (de, x, _) in filas.iter().take(tope) {
        if varios && *de != antes { let _ = writeln!(t, "{de}:"); antes = de }
        let _ = writeln!(t, "  {x}");
    }
    if total > tope { let _ = writeln!(t, "  … y {} más", total - tope); }
    if total == 0 { t.push_str("  nada\n") }
    let v: Vec<Value> = filas.into_iter().take(tope).map(|(de, _, mut j)| { if j.get("programa").is_none() { j["programa"] = json!(de) } j }).collect();
    dicho(t, json!({ "total": total, "resultados": v }))
}

/// La función de un programa nativo: también por el nombre que le haya puesto el usuario.
fn nativa(v: &Vista, t: &str) -> Option<usize> {
    let p = v.programa()?;
    correcciones::buscar(p, t).and_then(|d| v.por_dir.get(&d).copied()).or_else(|| p.funciones.iter().position(|f| v.nombre(f) == t))
}
fn ver(que: &Que, funcion: Option<&str>, fuente: Option<&str>, ensamblador: bool, programa: Option<&str>) -> Result<Dicho, Fin> {
    let vs = que.vistas(programa)?;
    if let Some(r) = fuente {
        let r = r.replace('\\', "/");
        let mut v: Vec<(&Vista, usize)> = vs.iter().flat_map(|v| (0..v.archivos.len()).map(move |k| (v, k))).filter(|(v, k)| { let c = corta(v, &v.archivos[*k]); c == r || c.ends_with(&format!("/{r}")) }).collect();
        if v.iter().any(|(v, k)| corta(v, &v.archivos[*k]) == r) { v.retain(|(v, k)| corta(v, &v.archivos[*k]) == r) }
        // El mismo archivo está en su programa y en el proyecto: basta uno.
        if v.len() > 1 && v.iter().any(|x| x.0.proyecto().is_none()) { v.retain(|x| x.0.proyecto().is_none()) }
        let (v, k) = match v[..] {
            [x] => x,
            [] => return Err(no_esta(format!("No hay ningún archivo {r}. Los que hay, con «listar archivos»."))),
            ref v => return Err(no_esta(format!("{r} puede ser {} archivos; di más de su ruta o el «--programa»: {}", v.len(), v.iter().take(10).map(|(v, k)| format!("{}/{}", v.doc.nombre, corta(v, &v.archivos[*k]))).collect::<Vec<_>>().join(", ")))),
        };
        let t = v.describir(k).map_or_else(|| leer_texto(&v.archivos[k]), |l| l.join("\n"));
        return dicho(format!("{}\n", t.trim_end()), json!({ "programa": v.doc.nombre, "archivo": corta(v, &v.archivos[k]), "texto": t }));
    }
    let t = funcion.unwrap_or_default();
    let v: Vec<(&Vista, usize)> = vs.iter().filter_map(|v| Some((v, nativa(v, t)?))).collect();
    if let [(v, i)] = v[..] && let Some(p) = v.programa() {
        let (f, a, inf) = (&p.funciones[i], v.abrir(i), v.informe(i));
        let mut o = format!("/* {} · {} · {} */\n{}\n", v.nombre(f), clave(f.dir), v.cat(i).nombre(), a.lineas.join("\n"));
        if let Some(r) = inf {
            let _ = writeln!(o, "\nEvidencia: {} entradas válidas, {:.0} % de las instrucciones ejecutadas", r.entradas_validas, r.cobertura * 100.0);
            for l in r.contraejemplo.iter().map(|c| format!("diferencia: {c}")).chain(r.limitaciones.iter().cloned()).chain(r.correcciones.iter().cloned()) { let _ = writeln!(o, "  {l}"); }
        }
        if ensamblador {
            o.push_str("\nEnsamblador:\n");
            for x in &f.instrucciones { let _ = writeln!(o, "  {:>#12x}  {:<24} {} {}{}", x.dir, x.bytes, x.nem, x.ops, v.notas.comentarios.get(&clave(x.dir)).map_or(String::new(), |c| format!("  ; {c}"))); }
        }
        let mut j = json!({ "programa": v.doc.nombre, "nombre": v.nombre(f), "direccion": clave(f.dir), "tamano": f.tam, "c": a.lineas.join("\n"), "error": f.error, "evidencia": inf, "referencias": f.refs });
        if ensamblador { j["instrucciones"] = f.instrucciones.iter().map(|x| json!({ "direccion": clave(x.dir), "bytes": x.bytes, "nemotecnico": x.nem, "operandos": x.ops, "comentario": v.notas.comentarios.get(&clave(x.dir)) })).collect() }
        return dicho(o, j);
    }
    if v.len() > 1 { return Err(no_esta(format!("Hay una función {t} en varios programas; di cuál con «--programa»: {}.", v.iter().map(|x| &x.0.doc.nombre[..]).collect::<Vec<_>>().join(", ")))) }
    // De uno que no es nativo, el trozo de su archivo hasta donde empieza lo siguiente que está a su altura.
    let (g, dirs, nodos) = grafo(&vs).ok_or_else(|| no_esta(format!("No hay ninguna función {t}.")))?;
    let n = consultar::funcion(g, t).map_err(no_esta)?;
    let x = &g.nodos[n as usize];
    let v = nodos.iter().position(|p| *p == x.programa).and_then(|k| dirs.get(k)).and_then(|d| vs.iter().find(|v| v.doc.dir == *d)).filter(|_| x.archivo != NADA && x.linea > 0).ok_or_else(|| no_esta(format!("De {} no se recuperó el código.", x.nombre)))?;
    if ensamblador { return Err(no_esta("El ensamblador es de los programas nativos.")) }
    let archivo = &g.nodos[x.archivo as usize].nombre;
    let texto = leer_texto(&v.doc.dir.join("fuentes").join(archivo));
    let ls: Vec<&str> = texto.lines().skip(x.linea as usize - 1).collect();
    let trozo = tramo(&ls).join("\n");
    dicho(format!("{archivo}:{}\n{trozo}\n", x.linea), json!({ "programa": v.doc.nombre, "id": g.id(n), "nombre": x.nombre, "archivo": archivo, "linea": x.linea, "texto": trozo }))
}
/// Las líneas de una función: hasta que se cierran sus llaves o, si no las usa, mientras sigan más adentro.
fn tramo<'a>(ls: &'a [&'a str]) -> &'a [&'a str] {
    let sangria = |l: &str| l.len() - l.trim_start().len();
    let Some(suya) = ls.first().map(|l| sangria(l)) else { return ls };
    let fin = ls.iter().enumerate().skip(1).find(|(_, l)| !l.trim().is_empty() && sangria(l) <= suya && !l.trim_start().starts_with(['{', ')']));
    match fin {
        Some((k, l)) if l.trim_start().starts_with(['}', ']']) || l.trim() == "end" || l.trim_start().starts_with("end") => &ls[..=k],
        Some((k, _)) => &ls[..k],
        None => ls,
    }
}

fn buscar(que: &Que, texto: &str, programa: Option<&str>, tope: usize) -> Result<Dicho, Fin> {
    if texto.is_empty() { return Err(no_esta("Di qué texto se busca.")) }
    let vs = que.vistas(programa)?;
    let (mut t, mut r) = (String::new(), vec![]);
    // Lo del proyecto es el mismo código, ordenado de otra forma.
    for v in vs.iter().filter(|v| v.proyecto().is_none()) {
        for (i, k, l) in v.buscar(texto, tope - r.len().min(tope)) {
            let donde = v.programa().map_or_else(|| corta(v, &v.archivos[i]), |p| v.nombre(&p.funciones[i]));
            let _ = writeln!(t, "{donde}:{}: {l}", k + 1);
            r.push(json!({ "programa": v.doc.nombre, "donde": donde, "linea": k + 1, "texto": l }));
        }
        if r.len() >= tope { break }
    }
    if r.is_empty() { t = format!("No aparece «{texto}».\n") }
    if r.len() >= tope { let _ = writeln!(t, "… solo los primeros {tope}; pide más con «--tope»"); }
    dicho(t, json!({ "resultados": r, "completo": r.len() < tope }))
}

fn mostrar_correcciones(que: &Que, vs: &[Vista]) -> Result<Dicho, Fin> {
    let (c, aviso) = Correcciones::cargar(&que.salida);
    if let Some(a) = aviso { return Err(Fin { codigo: 1, mensaje: a }) }
    let notas: Value = vs.iter().filter(|v| !v.notas.vacias()).map(|v| {
        let mut n = json!(v.notas);
        if !v.notas.resumenes.is_empty() {
            n["resumenes"] = v.notas.resumenes.iter().map(|(k, (t, m))| (k.clone(), json!({ "origen": "ia", "comprobado": false, "modelo": m, "texto": t }))).collect::<serde_json::Map<_, _>>().into();
        }
        (v.doc.nombre.clone(), n)
    }).collect::<serde_json::Map<_, _>>().into();
    let j = json!({ "programas": c.programas, "gestionados": c.gestionados, "anotaciones": notas });
    dicho(format!("{}\n", serde_json::to_string_pretty(&j).unwrap_or_default()), j)
}

fn corregir(que: &Que, c: &Cambio) -> Result<Dicho, Fin> {
    let mut vs = que.vistas(None)?;
    if c.nada() {
        if c.funcion.is_some() || c.dato.is_some() || c.tipo.is_some() { return Err(Fin { codigo: 2, mensaje: "di qué cambia: «--nombre», «--firma», «--es» o «--variable».".into() }) }
        return mostrar_correcciones(que, &vs);
    }
    let n = c.nombre.as_deref().map(str::trim);
    if let (Some(d), Some(t)) = (c.comentar, &c.texto) {
        let v = vs.iter_mut().find(|v| v.programa().is_some_and(|p| p.funciones.iter().any(|f| f.instrucciones.iter().any(|i| i.dir == d)))).ok_or_else(|| no_esta(format!("No hay ninguna instrucción en 0x{d:x}.")))?;
        v.comentar(d, t).map_err(|e| Fin { codigo: 1, mensaje: e })?;
        return dicho(format!("Comentario guardado en 0x{d:x}\n"), json!({ "aplicada": true, "direccion": clave(d) }));
    }
    // Lo que se nombra puede ser de un programa nativo o de otro.
    let en_nativo = c.objeto.is_none() && (vs.iter().any(|v| c.funcion.as_ref().is_some_and(|t| nativa(v, t).is_some())) || c.funcion.is_none() || !vs.iter().any(|v| matches!(v.doc.contenido, Contenido::Fuentes(_))))
        && vs.iter().any(|v| v.programa().is_some());
    if !en_nativo {
        if c.firma.is_some() || c.es.is_some() || c.definir.is_some() || c.quitar.is_some() || c.campo.is_some() { return Err(no_esta("Las firmas y las estructuras se corrigen en los programas nativos; en este el tipo ya viene en el archivo.")) }
        return corregir_gestionado(que, c, &vs, n.unwrap_or_default());
    }
    if let (Some(x), Some(t)) = (&c.variable, &c.funcion) {
        let (v, i) = vs.iter_mut().find_map(|v| nativa(v, t).map(|i| (v, i))).ok_or_else(|| no_esta(format!("No hay ninguna función {t}.")))?;
        let o = v.objetivo(i, x).filter(|o| matches!(o, Objetivo::Local(..))).ok_or_else(|| no_esta(format!("{x} no es una variable ni un parámetro de {t}.")))?;
        v.renombrar(&o, n.unwrap_or_default()).map_err(no_esta)?;
        return dicho(format!("{}\n", v.abrir(i).lineas.join("\n")), json!({ "aplicada": true, "c": v.abrir(i).lineas.join("\n") }));
    }
    let dirs: Vec<Option<(usize, u64)>> = vec![c.funcion.as_ref().and_then(|t| vs.iter().enumerate().find_map(|(k, v)| Some((k, v.programa()?.funciones[nativa(v, t)?].dir))))];
    let ps: Vec<&Programa> = vs.iter().filter_map(Vista::programa).collect();
    let de_dato = |p: &Programa, t: &str| {
        let d = t.strip_prefix("0x").and_then(|_| parse_hex(t));
        p.globales.iter().find(|g| d.map_or(g.nombre == t, |d| g.dir == d)).map(|g| g.dir)
    };
    let es_de = |t: &str| t.split('{').next().unwrap_or_default().trim().trim_start_matches("struct").trim().to_string();
    persistencia::corregir(&que.salida, |k| {
        if let Some(t) = &c.funcion {
            let (p, d) = dirs[0].and_then(|(k, d)| Some((vs[k].programa()?, d))).ok_or_else(|| format!("No hay ninguna función {t}."))?;
            if let Some(f) = &c.firma { k.firmar(p, d, f)? }
            n.map_or(Ok(()), |n| k.nombrar(p, d, n))
        } else if let Some(t) = &c.dato {
            let (p, d) = ps.iter().find_map(|p| Some((*p, de_dato(p, t)?))).ok_or_else(|| format!("No hay ningún dato {t}."))?;
            if let Some(t) = &c.es { k.tipar_dato(p, d, t)? }
            n.map_or(Ok(()), |n| k.nombrar_dato(p, d, n))
        } else if let Some(t) = &c.definir {
            // Con varios programas, el que ya tiene ese tipo; si no, el primero.
            let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == es_de(t))).or(ps.first()).ok_or("No hay ningún programa nativo.")?;
            k.definir(p, t).map(|_| ())
        } else if let Some(t) = &c.quitar {
            let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == *t)).ok_or_else(|| format!("No hay ninguna estructura que se llame {t}."))?;
            k.quitar_estructura(p, t)
        } else {
            let t = c.tipo.as_deref().unwrap_or_default();
            let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == t)).ok_or_else(|| format!("No hay ningún tipo que se llame {t}."))?;
            k.nombrar_tipo(p, t, c.campo, n.unwrap_or_default())
        }
    }).map_err(no_esta)?;
    let a = que.abrir(false)?;
    let (mut t, mut j) = (String::new(), json!({ "aplicada": true, "calculadas": a.calculadas }));
    for (k, d) in a.docs.iter().enumerate() {
        let Contenido::Nativo { programa, informes: Some(inf), .. } = &d.contenido else { continue };
        t += &resumir(Some(inf), None, &d.dir);
        if let Some(x) = c.definir.as_ref().and_then(|t| programa.tipos.iter().find(|x| x.nombre == es_de(t))) {
            let x = correcciones::definicion(x, &programa.tipos);
            let _ = writeln!(t, "{x}");
            j["definicion"] = json!(x);
        }
        if let Some(i) = dirs[0].filter(|x| x.0 == k).and_then(|x| programa.funciones.iter().position(|f| f.dir == x.1)) {
            let _ = writeln!(t, "  {} ({:?}): {}", programa.funciones[i].id, inf[i].nivel, inf[i].correcciones.join("; "));
            j["funcion"] = json!({ "nombre": programa.funciones[i].id, "direccion": clave(programa.funciones[i].dir), "nivel": inf[i].nivel, "correcciones": inf[i].correcciones });
        }
    }
    dicho(t, j)
}

/// Un nombre en un programa que no es nativo. Si no se puede poner solo se sabe al volver a escribirlo: entonces se quita.
fn corregir_gestionado(que: &Que, c: &Cambio, vs: &[Vista], nuevo: &str) -> Result<Dicho, Fin> {
    let (g, dirs, nodos) = grafo(vs).ok_or_else(|| no_esta("No se recuperó ningún programa: no hay nada que corregir."))?;
    let t = c.objeto.as_ref().or(c.funcion.as_ref()).or(c.tipo.as_ref()).or(c.dato.as_ref()).ok_or_else(|| no_esta("Di qué se corrige: «--objeto» o «--funcion»."))?;
    let n = if c.funcion.is_some() { consultar::funcion(g, t) } else { consultar::nombrable(g, t) }.map_err(no_esta)?;
    let x = &g.nodos[n as usize];
    if !matches!(x.clase, Clase::Clase | Clase::Tipo | Clase::Funcion | Clase::Campo | Clase::Dato) { return Err(no_esta(format!("{} es {}: se cambia el nombre de clases, funciones, campos y variables.", x.nombre, x.clase.texto().to_lowercase()))) }
    let v = nodos.iter().position(|p| *p == x.programa).and_then(|k| dirs.get(k)).and_then(|d| vs.iter().find(|v| v.doc.dir == *d));
    let Some((v, s)) = v.and_then(|v| if let Contenido::Fuentes(s) = &v.doc.contenido { Some((v, s)) } else { None }) else { return Err(no_esta("Eso es de un programa nativo: usa «--funcion», «--dato» o «--tipo».")) };
    let id = match &c.variable {
        None => x.id.clone(),
        Some(w) => {
            let a = if x.archivo == NADA { None } else { Some(&g.nodos[x.archivo as usize].nombre) }.ok_or_else(|| no_esta(format!("De {} no se recuperó el código.", x.nombre)))?;
            let hay = crate::motores::variables(a, &leer_texto(&v.doc.dir.join("fuentes").join(a)), g.nodos.iter().filter(|n| n.archivo == x.archivo));
            let suyas: Vec<&str> = hay.iter().filter(|h| lev_comun::grafo::renombrar::de_local(&h.id).is_some_and(|l| l.0 == x.id)).map(|h| &h.nombre[..]).collect();
            if !suyas.contains(&&w[..]) { return Err(no_esta(if suyas.is_empty() { format!("{} no tiene variables.", x.nombre) } else { format!("{w} no es una variable de {}. Tiene: {}.", x.nombre, suyas.join(", ")) })) }
            Correcciones::cargar(&que.salida).0.id_variable(&s.huella, &x.id, w)
        }
    };
    let mut antes = None;
    persistencia::corregir(&que.salida, |k| {
        antes = k.gestionados.get(&s.huella).and_then(|m| m.get(&id)).cloned();
        k.nombrar_gestionado(&s.huella, &id, nuevo)
    }).map_err(no_esta)?;
    let deshacer = || persistencia::corregir(&que.salida, |k| k.nombrar_gestionado(&s.huella, &id, antes.as_deref().unwrap_or("")));
    let a = que.abrir(false).inspect_err(|_| { let _ = deshacer(); })?;
    let ahora = a.docs.iter().find_map(|d| if let Contenido::Fuentes(x) = &d.contenido { Some(x).filter(|x| x.huella == s.huella) } else { None });
    if let Some((_, m)) = ahora.and_then(|x| x.rechazos.iter().find(|r| r.0 == id)) {
        deshacer().map_err(|e| Fin { codigo: 1, mensaje: e })?;
        // El resultado vuelve a ser el de antes.
        que.abrir(false)?;
        return Err(no_esta(format!("{} no se puede llamar «{nuevo}»: {m}.", c.variable.as_ref().unwrap_or(&x.nombre))));
    }
    let puesto = if c.variable.is_some() { nuevo.to_string() } else { a.grafo().and_then(|g| g.nodos.iter().find(|n| n.id == x.id && n.clase == x.clase)).map_or(nuevo.into(), |n| n.nombre.clone()) };
    dicho(format!("{} se llama ahora {puesto}\n", c.variable.as_ref().unwrap_or(&x.nombre)), json!({ "aplicada": true, "id": id, "antes": c.variable.as_ref().unwrap_or(&x.nombre), "ahora": puesto }))
}

fn motor_ia() -> Result<PathBuf, Fin> {
    ia::proceso::motor().ok_or_else(|| Fin { codigo: 1, mensaje: "no está «leviathan-ia», el programa que lleva el modelo: ponlo junto a Leviathan o di dónde está en la variable LEVIATHAN_IA".into() })
}
/// Una propuesta, para señalarla: la función y sobre qué es.
fn id_propuesta(d: u64, p: &ia::Propuesta) -> String { format!("{}/{}", clave(d), p.de) }

fn proponer(que: &Que, o: &Ia) -> Result<Dicho, Fin> {
    let mut vs = que.vistas(o.programa.as_deref())?;
    vs.retain(|v| v.programa().is_some());
    if vs.is_empty() { return Err(no_esta("Las propuestas son para programas nativos; en este los nombres ya vienen en el archivo.")) }
    let mal = |e: String| Fin { codigo: 1, mensaje: e };
    let pide = !o.funcion.is_empty() || o.todas;
    let mut avisos = vec![];
    if pide {
        let mut encargos = vec![];
        for t in &o.funcion {
            let (v, i) = vs.iter().find_map(|v| Some((v, nativa(v, t)?))).ok_or_else(|| no_esta(format!("No hay ninguna función {t}.")))?;
            let h = ia::contraste::Hechos::de(v, &[i]);
            encargos.push(ia::encargo(v, &h, i, o.nombres_en, o.razona.nivel(o.funcion.len() == 1)).ok_or_else(|| no_esta(format!("{t} no se pudo decompilar: no hay código que leer.")))?);
        }
        if o.todas {
            for v in &vs {
                let Some(p) = v.programa() else { continue };
                let cuales: Vec<usize> = (0..p.funciones.len()).filter(|i| ia::sin_nombre(v, &p.funciones[*i])).collect();
                let h = ia::contraste::Hechos::de(v, &cuales);
                encargos.extend(ia::orden(p, &cuales).into_iter().filter_map(|i| ia::encargo(v, &h, i, o.nombres_en, o.razona.nivel(false))));
            }
            encargos.truncate(o.tope.unwrap_or(usize::MAX));
        }
        if !encargos.is_empty() {
            let var = |p: &Option<PathBuf>, n: &str| p.clone().or_else(|| std::env::var_os(n).filter(|v| !v.is_empty()).map(PathBuf::from));
            let con = ia::proceso::Con { abierto: o.direccion.is_some(), servidor: var(&o.servidor, "LEVIATHAN_SERVIDOR"), modelo: var(&o.modelo, "LEVIATHAN_MODELO"), direccion: o.direccion.clone().unwrap_or_default(), nombre: o.nombre_modelo.clone().unwrap_or_default() };
            if !con.elegida() { return Err(Fin { codigo: 2, mensaje: "di quién lleva el modelo: «--servidor ruta/llama-server --modelo archivo.gguf», o «--direccion http://127.0.0.1:8080» si ya está abierto.".into() }) }
            con.comprobar().map_err(|e| Fin { codigo: 1, mensaje: format!("No se puede usar la IA: {e}.") })?;
            let a = ia::proceso::Ajustes { motor: motor_ia()?, con, cpu: o.cpu };
            let (mut ps, mut n, total, mut ultima) = (ia::Propuestas::cargar(&que.salida), 0, encargos.len(), std::time::Instant::now());
            let mut sin_guardar = Ok(());
            let r = ia::trabajar(&a, &encargos, &mut None, &Default::default(), &mut |v| { eprintln!("Va a ir lento, quizá varios minutos por función: {}. Se puede parar con Ctrl+C; lo ya hecho se conserva.", limpio(&v.porque)); true }, &mut |s| match s {
                ia::Suceso::Avance(_) => {}
                ia::Suceso::Listo(l) => eprintln!("{} en {}", limpio(&l.modelo), limpio(&l.donde)),
                ia::Suceso::Hecha { huella, dir, de } => {
                    n += 1;
                    eprintln!("[{n}/{total}] {}: {} propuestas", clave(dir), de.propuestas.len());
                    ps.poner(&huella, dir, de);
                    // Si se corta, lo ya hecho queda.
                    if ultima.elapsed().as_secs() >= 2 { sin_guardar = ps.guardar(&que.salida); ultima = std::time::Instant::now() }
                }
                ia::Suceso::Fallo { nombre, motivo } => {
                    n += 1;
                    eprintln!("[{n}/{total}] {}: {}", limpio(&nombre), limpio(&motivo));
                    avisos.push(json!({ "funcion": nombre, "motivo": motivo }));
                }
            });
            ps.guardar(&que.salida).and(sin_guardar).map_err(mal)?;
            if let Err(ia::proceso::Fallo::Proceso(e) | ia::proceso::Fallo::Pregunta(e)) = r { return Err(mal(e)) }
        }
    }
    let responde = o.aceptar_todas || o.rechazar_todas || !o.aceptar.is_empty() || !o.rechazar.is_empty();
    if responde {
        let mut ps = ia::Propuestas::cargar(&que.salida);
        let (dichas, acepta) = if o.aceptar_todas || !o.aceptar.is_empty() { (&o.aceptar, true) } else { (&o.rechazar, false) };
        let (mut hechas, mut repetir, mut fallos, mut faltan) = (0, false, vec![], dichas.clone());
        for v in &mut vs {
            let Some(huella) = v.programa().map(|p| p.huella.clone()) else { continue };
            let cuales: Vec<(u64, String)> = ps.pendientes(&huella).into_iter().filter(|(d, _, p)| if dichas.is_empty() { !acepta || p.en_grupo(&o.incluir) } else { dichas.contains(&id_propuesta(*d, p)) }).map(|(d, _, p)| (d, p.de.clone())).collect();
            faltan.retain(|x| !cuales.iter().any(|(d, de)| *x == format!("{}/{de}", clave(*d))));
            if cuales.is_empty() { continue }
            if acepta {
                let r = ia::aceptar(v, &mut ps, &que.salida, &cuales).map_err(mal)?;
                hechas += r.hechas;
                repetir |= r.repetir;
                fallos.extend(r.fallos);
            } else {
                ia::rechazar(&mut ps, &que.salida, &huella, &cuales).map_err(mal)?;
                hechas += cuales.len();
            }
        }
        if repetir { que.abrir(false)?; }
        if !faltan.is_empty() && hechas == 0 { return Err(no_esta(format!("No hay ninguna propuesta esperando que sea {}.", faltan.join(", ")))) }
        fallos.extend(faltan.into_iter().map(|x| (x, "no está entre las que esperan".into())));
        let mut t = format!("{hechas} propuestas {}\n", if acepta { "aceptadas" } else { "rechazadas" });
        let quedan: usize = vs.iter().filter_map(|v| Some(ps.pendientes(&v.programa()?.huella).len())).sum();
        if o.aceptar_todas && quedan > 0 { let _ = writeln!(t, "Quedan {quedan}: los nombres de función, parámetros y campos se aceptan de uno en uno, o con «--incluir»."); }
        for (q, e) in &fallos { let _ = writeln!(t, "  {q}: {e}"); }
        return dicho(t, json!({ if acepta { "aceptadas" } else { "rechazadas" }: hechas, "quedan": quedan, "sin_aplicar": fallos.iter().map(|(q, e)| json!({ "propuesta": q, "motivo": e })).collect::<Vec<_>>() }));
    }
    let ps = ia::Propuestas::cargar(&que.salida);
    let (mut t, mut filas) = (String::new(), vec![]);
    for v in &vs {
        let Some(p) = v.programa() else { continue };
        let mut antes = 0;
        for (d, f, x) in ps.pendientes(&p.huella) {
            let nombre = v.por_dir.get(&d).map_or(String::new(), |i| v.nombre(&p.funciones[*i]));
            if d != antes { let _ = writeln!(t, "{nombre} · {} · propuesta de la IA ({})", clave(d), f.modelo); antes = d }
            let _ = match &x.de[..] {
                "r" => writeln!(t, "  {}: {}", ia::SIN_COMPROBAR, x.texto),
                _ => writeln!(t, "  {:<9} {} → {}  {}", x.que(), x.antes, x.texto, x.motivo),
            };
            let _ = writeln!(t, "            {}", id_propuesta(d, x));
            filas.push(json!({ "id": id_propuesta(d, x), "programa": v.doc.nombre, "funcion": nombre, "direccion": clave(d), "clase": x.que(), "antes": x.antes, "propuesta": x.texto, "motivo": x.motivo, "modelo": f.modelo, "origen": "ia", "comprobado": false }));
        }
    }
    if filas.is_empty() { t = if pide { "La IA no propone nada que sirva.\n" } else { "No hay propuestas esperando. Pídelas con «--funcion» o «--todas».\n" }.into() }
    else { let _ = writeln!(t, "\nNada de esto está comprobado: con programas de nombres conocidos, la IA {}.", ia::ACIERTO); }
    dicho(t, json!({ "propuestas": filas, "medido": ia::ACIERTO, "fallos": avisos }))
}
