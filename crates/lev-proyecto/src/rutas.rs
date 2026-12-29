//! Rutas seguras: relativas, sin «..», válidas en cualquier sistema y sin choques. Y nombres sin repetir.
use rustc_hash::{FxHashMap, FxHashSet};

/// Reparte nombres distintos: `x`, `x_2`, `x_3`... Recuerda por dónde iba para no volver a contar.
#[derive(Default)]
pub struct Unicos {
    usados: FxHashSet<String>,
    sigue: FxHashMap<String, u32>,
}
impl Unicos {
    pub fn con(usados: &[&str]) -> Self {
        Unicos { usados: usados.iter().map(|s| s.to_string()).collect(), ..Default::default() }
    }
    /// `x_1`, `x_2`... sin usar nunca `x`.
    pub fn numera(&mut self, base: &str) -> String {
        self.sigue.entry(base.into()).or_insert(1);
        self.toma(base, |r| r != base)
    }
    /// `vale`: condición añadida que debe cumplir el nombre.
    pub fn toma(&mut self, base: &str, vale: impl Fn(&str) -> bool) -> String {
        if !self.usados.contains(base) && vale(base) {
            self.usados.insert(base.into());
            return base.into();
        }
        let k = self.sigue.entry(base.into()).or_insert(2);
        loop {
            let r = format!("{base}_{k}");
            *k += 1;
            if !self.usados.contains(&r) && vale(&r) {
                self.usados.insert(r.clone());
                return r;
            }
        }
    }
}

#[derive(Default)]
pub struct Rutas {
    archivos: FxHashSet<String>,
    carpetas: FxHashSet<String>,
    sigue: FxHashMap<String, u32>,
}

fn parte(s: &str) -> String {
    let mut r: String = s.chars().filter(|c| !c.is_control() && !"<>:\"|?*".contains(*c)).take(120).collect();
    r.truncate(r.trim_end_matches(['.', ' ']).len());
    let base = r.split('.').next().unwrap_or("").to_ascii_lowercase();
    let mala = matches!(base.as_str(), "con" | "prn" | "aux" | "nul") || base.len() == 4 && (base.starts_with("com") || base.starts_with("lpt")) && base.as_bytes()[3].is_ascii_digit();
    if mala { format!("_{r}") } else { r }
}

impl Rutas {
    /// Reserva una ruta parecida a la pedida que no choque con ninguna anterior.
    pub fn unica(&mut self, ruta: &str) -> String {
        let mut v: Vec<String> = ruta.split(['/', '\\']).filter(|x| !matches!(*x, "" | "." | "..")).map(parte).filter(|x| !x.is_empty()).collect();
        let nombre = v.pop().unwrap_or_else(|| "sin_nombre".into());
        let mut dir = String::new();
        for mut p in v.into_iter().take(40) {
            while self.archivos.contains(&(dir.clone() + &p).to_lowercase()) { p.push('_') }
            dir = dir + &p;
            self.carpetas.insert(dir.to_lowercase());
            dir.push('/');
        }
        let (a, e) = match nombre.rfind('.') { Some(k) if k > 0 => nombre.split_at(k), _ => (nombre.as_str(), "") };
        let mut r = format!("{dir}{nombre}");
        let k = self.sigue.entry(r.to_lowercase()).or_insert(2);
        while self.carpetas.contains(&r.to_lowercase()) || !self.archivos.insert(r.to_lowercase()) {
            r = format!("{dir}{a}_{k}{e}");
            *k += 1;
        }
        r
    }
}
