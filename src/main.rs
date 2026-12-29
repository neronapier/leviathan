#![cfg_attr(all(windows, not(debug_assertions)), windows_subsystem = "windows")]
use anyhow::{bail, Result};
use clap::{Parser, Subcommand};
use leviathan::{analisis::*, bruto, exportar, ficha, verificar::*};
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
    Decompilar {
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
        /// Escribir además, junto al C, las funciones en JSON, la evidencia en CSV y el grafo de llamadas en DOT.
        #[arg(long)]
        exportar: bool,
        /// Código máquina sin formato (firmware, volcados): x86-64, x86, arm64, riscv64, riscv32, arm32, thumb, mips32, mips32el,
        /// mips64, mips64el, ppc32, ppc64 o ppc64le.
        #[arg(long, value_name = "PROCESADOR")]
        bruto: Option<bruto::Maquina>,
        /// Dirección del primer byte, en hexadecimal.
        #[arg(long, value_parser = bruto::direccion, default_value = "0", requires = "bruto")]
        base: u64,
        /// Dirección donde empieza la ejecución; si falta, la del primer byte.
        #[arg(long, value_parser = bruto::direccion, requires = "bruto")]
        entrada: Option<u64>,
    },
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
        Some(Orden::Decompilar { archivo, salida, entradas, modismos, sin_demostrar, bruto, base, entrada, exportar }) => {
            let op = Opciones { entradas, saturar: modismos, demostrar: !sin_demostrar, bruto: bruto.map(|maquina| bruto::Bruto { maquina, base, entrada: entrada.unwrap_or(base) }), ..Default::default() };
            let (docs, proyecto) = analizar_con_proyecto(&archivo, &salida, &op, &Control::default())?;
            let mut fallos = 0;
            for d in &docs {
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
            if let Some(p) = proyecto.as_ref().map(|r| &r.proyecto) {
                println!("Proyecto reconstruido: {} módulos, {} archivos en {}", p.modulos.len(), p.archivos.len(), salida.join(PROYECTO).display());
                notas(&p.notas);
            }
            if fallos > 0 {
                bail!("{fallos} de {} programas no se pudieron decompilar", docs.len());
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
