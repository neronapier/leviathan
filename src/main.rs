#![cfg_attr(all(windows, not(debug_assertions)), windows_subsystem = "windows")]
use clap::Parser;
use leviathan::{consola, gui};

fn main() -> std::process::ExitCode {
    let c = consola::Cli::parse();
    match c.orden {
        Some(o) => consola::ejecutar(o).into(),
        None => match gui::abrir(c.archivo) {
            Ok(()) => 0.into(),
            Err(e) => {
                eprintln!("error: no se pudo abrir la ventana: {e:#}");
                1.into()
            }
        },
    }
}
