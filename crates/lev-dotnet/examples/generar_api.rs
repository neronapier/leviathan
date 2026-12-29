//! Genera `datos/api.bin` a partir de los ensamblados de referencia del SDK.
//! Uso: generar_api <carpeta con .dll>... <salida>
use lev_dotnet::api::{Escritor, InfoTipo};
use lev_dotnet::meta::t;
use lev_dotnet::modulo::Modulo;
use std::sync::Arc;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (salida, carpetas) = args.split_last().expect("faltan argumentos");
    let mut dlls: Vec<_> = carpetas
        .iter()
        .flat_map(|c| std::fs::read_dir(c).unwrap().map(|e| e.unwrap().path()))
        .filter(|p| p.extension().is_some_and(|e| e == "dll"))
        .collect();
    dlls.sort();
    let mut infos: Vec<InfoTipo> = Vec::new();
    for p in &dlls {
        let d = std::fs::read(p).unwrap();
        let Ok(m) = Modulo::abrir(&d) else { continue };
        for i in 2..=m.n_tipos() {
            let mut x = i;
            let publico = loop {
                let v = m.meta.celda(t::TYPEDEF, x, 0) & 7;
                let p = m.padre[x as usize];
                if !matches!(v, 1 | 2 | 4 | 7) {
                    break false;
                }
                if p == 0 {
                    break v == 1;
                }
                x = p;
            };
            if !publico {
                continue;
            }
            let mut info: InfoTipo = Arc::unwrap_or_clone(m.info_def(i));
            for v in info.metodos.values_mut() {
                v.retain(|x| matches!(m.meta.celda(t::METHOD, x.fila, 2) & 7, 4..=6));
            }
            info.metodos.retain(|_, v| !v.is_empty());
            let vis: Vec<bool> = m.campos_de(i).map(|f| matches!(m.meta.celda(t::FIELD, f, 0) & 7, 4..=6)).collect();
            let mut k = 0;
            info.campos.retain(|_| {
                k += 1;
                vis[k - 1]
            });
            if !info.valores.is_empty() {
                info.campos.clear();
            }
            infos.push(info);
        }
    }
    let mut e = Escritor::default();
    infos.iter().for_each(|i| e.registrar(i));
    infos.iter().for_each(|i| e.agregar(i));
    let b = e.terminar();
    println!("{} tipos, {} bytes", infos.len(), b.len());
    std::fs::write(salida, b).unwrap();
}
