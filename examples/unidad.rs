//! Guarda en JSON lo que el decompilador entrega a lev-proyecto, para medirlo con `medir` (UNIDADES=carpeta).
//! `unidad carpeta binario...`
use leviathan::{nativo, verificar::Opciones};

fn main() -> anyhow::Result<()> {
    let mut a = std::env::args().skip(1);
    let c = std::path::PathBuf::from(a.next().unwrap_or_default());
    std::fs::create_dir_all(&c)?;
    for r in a {
        let n = std::path::Path::new(&r).file_name().unwrap_or_default().to_string_lossy().into_owned();
        // Las entradas de comparación no influyen en el material: bastan pocas.
        let (p, ..) = nativo::decompilar(&std::fs::read(&r)?, &n, &Opciones { entradas: 1, ..Default::default() }, &Default::default())?;
        std::fs::write(c.join(format!("{n}.json")), serde_json::to_vec(&p.unidad)?)?;
    }
    Ok(())
}
