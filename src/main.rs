#![cfg_attr(all(windows, not(debug_assertions)), windows_subsystem = "windows")]
use anyhow::{bail, Result};
use clap::{Parser, Subcommand};
use leviathan::{analisis::*, bruto, consultar, correcciones, exportar, ficha, persistencia, verificar::*};
use std::path::{Path, PathBuf};

/// Leviathan: decompilador multiplataforma con evidencia graduada de equivalencia.
/// Sin argumentos, o con la ruta de un programa, abre la ventana.
#[derive(Parser)]
#[command(version, args_conflicts_with_subcommands = true)]
struct Cli {
    #[command(subcommand)]
    orden: Option<Orden>,
    /// Programa que se abre en la ventana.
    archivo: Option<PathBuf>,
}
#[derive(Subcommand)]
enum Orden {
    /// Muestra la ficha de cada archivo: formato, tipo, compilador, lenguaje y si es decompilable.
    Identificar { archivos: Vec<PathBuf> },
    /// Lista los motores de lenguaje disponibles.
    Motores,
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
    /// Corrige un nombre, una firma o un tipo y repite solo lo que depende de ello. Sin correcciones, muestra las que hay.
    /// Se usan las mismas opciones con las que se decompiló.
    Corregir {
        #[command(flatten)]
        que: Que,
        /// Función, por su nombre o su dirección (0x401000).
        #[arg(long, group = "objeto")]
        funcion: Option<String>,
        /// Dato, por su nombre o su dirección.
        #[arg(long, group = "objeto")]
        dato: Option<String>,
        /// Estructura recuperada, por su nombre.
        #[arg(long, group = "objeto")]
        tipo: Option<String>,
        /// Campo de la estructura, por su desplazamiento (0x10).
        #[arg(long, requires = "tipo", value_parser = bruto::direccion)]
        campo: Option<u64>,
        /// Nombre nuevo; vacío, el que tenía.
        #[arg(long, requires = "objeto")]
        nombre: Option<String>,
        /// Define una estructura, o la cambia si ya existe: «struct cuenta { int id; char nombre[24]; struct cuenta *otra; }».
        /// Para usarla, ponla después en una firma o en un dato.
        #[arg(long, group = "objeto", conflicts_with = "nombre")]
        definir: Option<String>,
        /// Quita una estructura definida con «--definir».
        #[arg(long, group = "objeto", conflicts_with = "nombre")]
        quitar: Option<String>,
        /// Lo que hay en el dato: «struct cuenta», o «struct cuenta *» si apunta a una; vacío, lo que se deduzca.
        #[arg(long, requires = "dato", value_name = "TIPO")]
        es: Option<String>,
        /// Prototipo de C, como «int suma(struct cuenta *c, uint64_t n)»; vacío, el deducido.
        #[arg(long, requires = "funcion")]
        firma: Option<String>,
    },
    /// Pregunta por lo que se sabe del programa: quién llama, quién usa, cómo se llega. Sin pregunta, un resumen.
    /// Si no está analizado con las mismas opciones, se analiza antes.
    Consultar {
        #[command(flatten)]
        que: Que,
        #[command(flatten)]
        pregunta: consultar::Pregunta,
    },
}
#[derive(clap::Args)]
struct Que {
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
}
impl Que {
    fn opciones(&self) -> Opciones {
        Opciones { entradas: self.entradas, saturar: self.modismos, demostrar: !self.sin_demostrar, bruto: self.bruto.map(|maquina| bruto::Bruto { maquina, base: self.base, entrada: self.entrada.unwrap_or(self.base) }), ..Default::default() }
    }
    fn abrir(&self, repetir: bool) -> Result<persistencia::Abierto> {
        let ini = std::time::Instant::now();
        let a = persistencia::abrir(&self.archivo, &self.salida, &self.opciones(), repetir, &Control::default())?;
        a.avisos.iter().for_each(|x| eprintln!("aviso: {x}"));
        let t = ini.elapsed().as_secs_f32();
        if a.guardado {
            println!("Análisis guardado, reabierto en {t:.2} s");
        } else {
            println!("Análisis terminado en {t:.2} s: {} funciones calculadas", a.calculadas);
        }
        Ok(a)
    }
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.orden {
        None => leviathan::gui::abrir(cli.archivo),
        Some(Orden::Motores) => {
            println!("{:<20} código máquina -> C, con verificación", "lev-nucleo");
            for m in leviathan::motores::MOTORES {
                println!("{:<20} {} -> {}", m.nombre, m.lenguaje, m.salida);
            }
            let p = &*leviathan::motores::PLUGINS;
            println!("\nPlugins en {}: {}", p.carpeta.display(), p.motores.len());
            for m in &p.motores {
                println!("{:<20} {} -> {}", m.nombre, m.lenguaje, m.salida);
            }
            for (r, e) in &p.rechazados {
                println!("  rechazado {}: {e}", r.display());
            }
            Ok(())
        }
        Some(Orden::Identificar { archivos }) => {
            for a in archivos {
                println!("{}", a.display());
                match std::fs::read(&a) {
                    Ok(b) => println!("{}\n", ficha::analizar(&b)),
                    Err(e) => println!("  no se pudo leer: {e}\n"),
                }
            }
            Ok(())
        }
        Some(Orden::Corregir { que, funcion, dato, tipo, campo, nombre, definir, quitar, es, firma }) => {
            let docs = que.abrir(false)?.docs;
            let ps: Vec<_> = docs.iter().filter_map(|d| if let Contenido::Nativo { programa, .. } = &d.contenido { Some(&**programa) } else { None }).collect();
            if nombre.is_none() && firma.is_none() && definir.is_none() && quitar.is_none() && es.is_none() {
                let (c, aviso) = correcciones::Correcciones::cargar(&que.salida);
                if let Some(a) = aviso { bail!(a) }
                println!("{}", serde_json::to_string_pretty(&c.programas)?);
                return Ok(());
            }
            let de_dato = |p: &leviathan::modelo::Programa, t: &str| {
                let d = t.strip_prefix("0x").and_then(|h| u64::from_str_radix(h, 16).ok());
                p.globales.iter().find(|g| d.map_or(g.nombre == t, |d| g.dir == d)).map(|g| g.dir)
            };
            let n = nombre.as_deref().map(str::trim);
            persistencia::corregir(&que.salida, |c| {
                if let Some(t) = &funcion {
                    let (p, d) = ps.iter().find_map(|p| Some((*p, correcciones::buscar(p, t)?))).ok_or_else(|| format!("No hay ninguna función {t}."))?;
                    if let Some(f) = &firma { c.firmar(p, d, f)? }
                    n.map_or(Ok(()), |n| c.nombrar(p, d, n))
                } else if let Some(t) = &dato {
                    let (p, d) = ps.iter().find_map(|p| Some((*p, de_dato(p, t)?))).ok_or_else(|| format!("No hay ningún dato {t}."))?;
                    if let Some(t) = &es { c.tipar_dato(p, d, t)? }
                    n.map_or(Ok(()), |n| c.nombrar_dato(p, d, n))
                } else if let Some(t) = &definir {
                    // Con varios programas, el que ya tiene ese tipo; si no, el primero.
                    let n = t.split('{').next().unwrap_or_default().trim().trim_start_matches("struct").trim();
                    let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == n)).or(ps.first()).ok_or("No hay ningún programa nativo.")?;
                    c.definir(p, t).map(|_| ())
                } else if let Some(t) = &quitar {
                    let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == *t)).ok_or_else(|| format!("No hay ninguna estructura que se llame {t}."))?;
                    c.quitar_estructura(p, t)
                } else {
                    let t = tipo.as_deref().unwrap_or_default();
                    let p = ps.iter().find(|p| p.tipos.iter().any(|x| x.nombre == t)).ok_or_else(|| format!("No hay ningún tipo que se llame {t}."))?;
                    c.nombrar_tipo(p, t, campo, n.unwrap_or_default())
                }
            }).map_err(|e| anyhow::anyhow!(e))?;
            let docs = que.abrir(false)?.docs;
            for d in &docs {
                let Contenido::Nativo { programa, informes: Some(inf), .. } = &d.contenido else { continue };
                resumir(Some(inf), None, &d.dir);
                if let Some(t) = definir.as_ref().and_then(|t| programa.tipos.iter().find(|x| x.nombre == t.split('{').next().unwrap_or_default().trim().trim_start_matches("struct").trim())) {
                    println!("{}", correcciones::definicion(t, &programa.tipos));
                }
                let suya = funcion.as_ref().and_then(|t| correcciones::buscar(programa, n.filter(|n| !n.is_empty()).unwrap_or(t)).or_else(|| correcciones::buscar(programa, t)));
                if let Some(i) = suya.and_then(|d| programa.funciones.iter().position(|f| f.dir == d)) {
                    println!("  {} ({:?}): {}", programa.funciones[i].id, inf[i].nivel, inf[i].correcciones.join("; "));
                }
            }
            Ok(())
        }
        Some(Orden::Consultar { que, pregunta }) => {
            let a = que.abrir(false)?;
            let g = a.grafo().ok_or_else(|| anyhow::anyhow!("no se recuperó ningún programa: no hay nada que consultar"))?;
            print!("{}", consultar::consultar(g, &pregunta).map_err(|e| anyhow::anyhow!(e))?);
            Ok(())
        }
        Some(Orden::Decompilar { que, repetir, exportar }) => {
            let a = que.abrir(repetir)?;
            let docs = &a.docs;
            let salida = &que.salida;
            let programas = docs.iter().filter(|d| !matches!(d.contenido, Contenido::Proyecto { .. })).count();
            let mut fallos = 0;
            for d in docs.iter().filter(|d| !matches!(d.contenido, Contenido::Proyecto { .. })) {
                println!("{}\n{}", d.nombre, d.ficha);
                match &d.contenido {
                    Contenido::Nativo { informes, aviso, programa } => {
                        resumir(informes.as_deref(), aviso.as_deref(), &d.dir);
                        for (e, _) in exportar::FORMATOS.iter().filter(|_| exportar) {
                            if let Some(t) = exportar::generar(e, &d.nombre, programa, informes.as_deref().unwrap_or_default(), &|f| f.id.clone()) {
                                std::fs::write(d.dir.join(format!("programa.{e}")), t)?;
                            }
                        }
                    }
                    Contenido::Fuentes(s) => {
                        println!("  {}: {} archivos en {} (sin verificar)", s.lenguaje, s.archivos, d.dir.join("fuentes").display());
                        notas(&s.notas);
                    }
                    Contenido::Recursos(v) => {
                        let abiertos: usize = v.iter().map(|r| r.abiertos.len()).sum();
                        println!("  {} recursos, {abiertos} archivos en formatos abiertos, en {}", v.len(), d.dir.display());
                        v.iter().flat_map(|r| r.notas.iter().map(move |n| (&r.ruta, n))).take(20).for_each(|(r, n)| println!("  nota: {r}: {n}"));
                    }
                    Contenido::Proyecto { .. } => {}
                    Contenido::Fallo(e) => {
                        fallos += 1;
                        eprintln!("  error: {e}");
                    }
                }
                println!();
            }
            if let Some(p) = docs.iter().find_map(|d| if let Contenido::Proyecto { proyecto, .. } = &d.contenido { Some(proyecto) } else { None }) {
                println!("Proyecto reconstruido: {} módulos, {} archivos en {}", p.modulos.len(), p.archivos.len(), salida.join(PROYECTO).display());
                notas(&p.notas);
            }
            if let Some(g) = a.grafo().filter(|_| exportar) {
                for f in lev_comun::grafo::Formato::TODOS { std::fs::write(salida.join(format!("grafo.{}", f.extension())), lev_comun::grafo::exportar(g, f))? }
            }
            if fallos > 0 {
                bail!("{fallos} de {programas} programas no se pudieron decompilar");
            }
            Ok(())
        }
    }
}

/// Las primeras notas; todas quedan en el informe del proyecto o a la vista en la ventana.
fn notas(v: &[String]) {
    v.iter().take(12).for_each(|n| println!("  nota: {n}"));
    if v.len() > 12 {
        println!("  … y {} notas más", v.len() - 12);
    }
}

fn resumir(inf: Option<&[Informe]>, aviso: Option<&str>, dir: &Path) {
    if let Some(a) = aviso {
        println!("  aviso: {a}");
    }
    if let Some(v) = inf {
        let n = |x: Nivel| v.iter().filter(|r| r.nivel == x && !r.diverge).count();
        println!(
            "  {} funciones | N3: {} | N2: {} | N1: {} | N0: {} | incorrectas detectadas: {}",
            v.len(), n(Nivel::N3), n(Nivel::N2), n(Nivel::N1), n(Nivel::N0), v.iter().filter(|r| r.diverge).count()
        );
    } else {
        println!("  sin verificar");
    }
    println!("  resultados en {}", dir.display());
}
