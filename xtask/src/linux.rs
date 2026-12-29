//! Linux: `tar.gz` para cualquier distribución y `.deb`, en x86-64 y ARM64.
use crate::{Enlace, Obra, Pieza, Programa, herramientas, icono, tar_gz};
use anyhow::{Result, ensure};

/// glibc más antigua que se admite: la mínima de Rust. zig enlaza contra ella tenga lo que tenga este equipo.
const GLIBC: (u32, u32) = (2, 17);
const DESTINOS: [(&str, &str, &str, &str); 2] = [
    ("x86_64-unknown-linux-gnu", "x86_64-linux-gnu.2.17", "x86_64", "amd64"),
    ("aarch64-unknown-linux-gnu", "aarch64-linux-gnu.2.17", "aarch64", "arm64"),
];
const TAMANOS: [u32; 7] = [16, 24, 32, 48, 128, 256, 512];

pub fn hacer(o: &Obra) -> Result<Vec<String>> {
    let cargo = herramientas::rust(&o.trabajo, &DESTINOS.map(|d| d.0))?;
    let mut hechos = Vec::new();
    for (destino, zig, arq, deb) in DESTINOS {
        let mut comun = vec![];
        for (que, ruta) in [(Programa::Leviathan, "bin/leviathan"), (Programa::Ia, "bin/leviathan-ia")] {
            let b = std::fs::read(o.compila(que, &cargo, destino, Enlace { zig, ..Default::default() })?)?;
            portable(&b)?;
            comun.push(Pieza(ruta.into(), b, true));
        }
        comun.push(Pieza("share/applications/leviathan.desktop".into(), o.dato("leviathan.desktop")?.into(), false));
        comun.push(Pieza("share/mime/packages/leviathan.xml".into(), o.dato("leviathan.xml")?.into(), false));
        for n in TAMANOS { comun.push(Pieza(format!("share/icons/hicolor/{n}x{n}/apps/leviathan.png"), icono::png(n)?, false)) }
        let lic = o.licencias(&cargo, destino)?;
        let n = format!("{}-{}-linux-{arq}", o.nombre(), o.version);
        // El .deb, con lo mismo en /usr.
        comun.push(Pieza(format!("share/doc/{}/copyright", o.nombre()), lic.clone().into(), false));
        let d = format!("{}_{}_{deb}.deb", o.nombre(), o.version);
        std::fs::write(o.salida.join(&d), paquete_deb(o, deb, &comun)?)?;
        // Y el archivo único, que funciona donde se descomprima.
        comun.pop();
        comun.push(Pieza("instalar.sh".into(), o.dato("instalar.sh")?.into(), true));
        comun.push(Pieza("LEEME.txt".into(), o.leeme("linux")?.into(), false));
        comun.push(Pieza("LICENCIAS.txt".into(), lic.into(), false));
        std::fs::write(o.salida.join(format!("{n}.tar.gz")), tar_gz(&format!("{n}/"), &comun, o.fecha)?)?;
        hechos.extend([d, format!("{n}.tar.gz")]);
    }
    Ok(hechos)
}
/// Comprueba que solo se enlaza con glibc y con versiones que no pasan de la admitida.
fn portable(b: &[u8]) -> Result<()> {
    let e = goblin::elf::Elf::parse(b)?;
    let raras: Vec<_> = e.libraries.iter().filter(|l| !["libc.", "libm.", "libdl.", "libpthread.", "librt.", "libutil.", "ld-linux"].iter().any(|x| l.starts_with(x))).collect();
    ensure!(raras.is_empty(), "el programa necesita al arrancar {raras:?}");
    for v in e.verneed.iter().flat_map(|v| v.iter()).flat_map(|n| n.iter().filter_map(|a| e.dynstrtab.get_at(a.vna_name)).collect::<Vec<_>>()) {
        let Some(n) = v.strip_prefix("GLIBC_") else { continue };
        let mut p = n.split('.').map(|x| x.parse().unwrap_or(u32::MAX));
        ensure!((p.next().unwrap_or(0), p.next().unwrap_or(0)) <= GLIBC, "el programa necesita {v}");
    }
    Ok(())
}
fn paquete_deb(o: &Obra, arq: &str, piezas: &[Pieza]) -> Result<Vec<u8>> {
    let kb: usize = piezas.iter().map(|p| p.1.len().div_ceil(1024)).sum();
    // Las dos ediciones instalan el mismo programa: una quita la otra.
    let paquete = if o.libre { "leviathan-libre\nConflicts: leviathan\nReplaces: leviathan" } else { "leviathan" };
    let control = o.dato("control")?.replace("@PAQUETE@", paquete).replace("@ARQ@", arq).replace("@KB@", &kb.to_string());
    let datos = tar_gz("./usr/", piezas, o.fecha)?;
    let mut v = b"!<arch>\n".to_vec();
    for (n, b) in [("debian-binary", b"2.0\n".to_vec()), ("control.tar.gz", tar_gz("./", &[Pieza("control".into(), control.into(), false)], o.fecha)?), ("data.tar.gz", datos)] {
        v.extend(format!("{n:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", o.fecha, 0, 0, 100644, b.len()).bytes());
        let impar = b.len() % 2;
        v.extend(b);
        v.resize(v.len() + impar, b'\n');
    }
    Ok(v)
}

#[cfg(test)]
mod pruebas {
    use super::*;
    use std::io::Read;
    #[test]
    fn el_tar_se_lee_y_es_siempre_igual() {
        let p = [Pieza("bin/x".into(), b"hola".to_vec(), true), Pieza("bin/y".into(), vec![], false)];
        let v = tar_gz("./usr/", &p, 7).unwrap();
        assert_eq!(v, tar_gz("./usr/", &p, 7).unwrap());
        let mut t = Vec::new();
        flate2::read::GzDecoder::new(&v[..]).read_to_end(&mut t).unwrap();
        let mut a = tar::Archive::new(&t[..]);
        let r: Vec<_> = a.entries().unwrap().map(|e| { let e = e.unwrap(); (e.path_bytes().into_owned(), e.header().mode().unwrap(), e.size()) }).collect();
        assert_eq!(r, [(b"usr/".to_vec(), 0o755, 0), (b"usr/bin/".to_vec(), 0o755, 0), (b"usr/bin/x".to_vec(), 0o755, 4), (b"usr/bin/y".to_vec(), 0o644, 0)]);
    }
}
