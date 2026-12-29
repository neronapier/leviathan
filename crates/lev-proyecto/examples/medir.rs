//! Mide módulos y estructuras frente al DWARF. `medir [--ajustar | --escala] nombre...`; cada nombre es `bin/X` con su `bin/X.dbg`.
#[path = "../tests/apoyo/mod.rs"]
mod apoyo;
use apoyo::*;
use lev_proyecto::{grafo::*, modulos::*, origen::*, *};
use rayon::prelude::*;
use std::collections::BTreeMap;

struct Caso { nombre: String, m: Material, v: verdad::Verdad }

fn cargar(n: &str) -> Caso {
    let nombre = n.rsplit('/').next().unwrap();
    // Con UNIDADES=carpeta se mide lo que sacó el decompilador real (`examples/unidad.rs` de la aplicación).
    let u = match std::env::var("UNIDADES") {
        Ok(c) => serde_json::from_slice(&std::fs::read(format!("{c}/{nombre}.json")).unwrap()).unwrap(),
        Err(_) => extraer::unidad(nombre, &std::fs::read(n).unwrap()),
    };
    let v = verdad::leer(&std::fs::read(format!("{n}.dbg")).unwrap());
    Caso { nombre: n.rsplit('/').next().unwrap().into(), m: Material { nombre: n.into(), unidades: vec![u] }, v }
}
/// Posiciones con módulo conocido y su módulo.
fn reales(i: &Indice, v: &verdad::Verdad) -> Vec<Option<u32>> {
    let mut num = BTreeMap::new();
    i.f.iter().map(|f| v.func.get(&f.dir).map(|r| { let n = num.len() as u32; *num.entry(r.modulo.clone()).or_insert(n) })).collect()
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let casos: Vec<Caso> = a.iter().filter(|x| !x.starts_with("--")).collect::<Vec<_>>().par_iter().map(|n| cargar(n)).collect();
    if a.iter().any(|x| x == "--ajustar") {
        // Frecuencia con la que cada lazo queda dentro de un módulo, frente a dos funciones cualesquiera a esa distancia.
        let mut t = vec![[[0f64; 2]; TRAMOS]; CLASES];
        let mut b = [[0f64; 2]; TRAMOS];
        let mut tam = vec![];
        for c in &casos {
            let i = Indice::nuevo(&c.m.unidades[0], 0);
            let re = reales(&i, &c.v);
            let prop: Vec<u32> = (0..i.f.len() as u32).filter(|k| re[*k as usize].is_some()).collect();
            let r: Vec<u32> = prop.iter().map(|k| re[*k as usize].unwrap()).collect();
            let p = 1.0 / prop.len() as f64; // cada programa pesa igual
            for x in lazos(&i, &prop).0 { t[x.clase as usize][tramo(x.b - x.a)][(r[x.a as usize] == r[x.b as usize]) as usize] += p }
            for d in 1..120usize { for k in 0..r.len().saturating_sub(d) { b[tramo(d as u32)][(r[k] == r[k + d]) as usize] += p } }
            let mut m = BTreeMap::new();
            r.iter().for_each(|x| *m.entry(*x).or_insert(0u32) += 1);
            tam.extend(m.values().map(|x| (*x as f64).ln()));
        }
        let med = tam.iter().sum::<f64>() / tam.len() as f64;
        println!("tamaño: media {med:.2} desv {:.2} ({} módulos)", (tam.iter().map(|x| (x - med).powi(2)).sum::<f64>() / tam.len() as f64).sqrt(), tam.len());
        let base: Vec<f64> = b.iter().map(|x| (x[1] + 1e-3) / (x[0] + x[1] + 2e-3)).collect();
        for (k, f) in t.iter().enumerate() {
            // Con pocos casos manda la base.
            let w: Vec<String> = (0..TRAMOS).map(|d| format!("{:.3}", ((f[d][1] + 0.05 * base[d]) / (f[d][0] + f[d][1] + 0.05)).min(0.99))).collect();
            println!("        [{}], // {}", w.join(", "), NOMBRES[k]);
        }
        println!("    base: [{}],", base.iter().map(|x| format!("{x:.3}")).collect::<Vec<_>>().join(", "));
        return;
    }
    if a.iter().any(|x| x == "--escala") { return escala(&casos) }
    let mut w = PESOS.clone();
    // PRUEBA=orden,escala,media,desv
    if let Ok(x) = std::env::var("PRUEBA") {
        let x: Vec<f32> = x.split(',').map(|x| x.parse().unwrap()).collect();
        (w.orden, w.escala, w.media, w.desv) = (x[0], x[1], x[2], x[3]);
    }
    println!("{:<20}{:>6}{:>6}{:>6} | ARI: {:>7}{:>8}{:>8}{:>8}", "programa", "func", "reales", "nuest", "nuestro", "bloq20", "bloq=k", "uno");
    let mut s = [0f64; 4];
    for c in &casos {
        let i = Indice::nuevo(&c.m.unidades[0], 0);
        let o = separar(&i);
        let g = agrupar(&i, &o, &w);
        let re = reales(&i, &c.v);
        let mut n = vec![0u32; i.f.len()];
        g.iter().enumerate().for_each(|(k, g)| g.funciones.iter().for_each(|f| n[*f as usize] = k as u32));
        let v: Vec<usize> = (0..n.len()).filter(|k| re[*k].is_some()).collect();
        let r: Vec<u32> = v.iter().map(|k| re[*k].unwrap()).collect();
        let k = r.iter().max().unwrap() + 1;
        let x = [
            rand_ajustado(&r, &v.iter().map(|k| n[*k]).collect::<Vec<_>>()),
            rand_ajustado(&r, &(0..v.len() as u32).map(|p| p / 20).collect::<Vec<_>>()),
            rand_ajustado(&r, &(0..v.len()).map(|p| (p * k as usize / v.len()) as u32).collect::<Vec<_>>()),
            rand_ajustado(&r, &vec![0; v.len()]),
        ];
        println!("{:<20}{:>6}{:>6}{:>6} |      {:>7.3}{:>8.3}{:>8.3}{:>8.3}", c.nombre, v.len(), k, g.iter().filter(|g| g.origen == Origen::Propio).count(), x[0], x[1], x[2], x[3]);
        s.iter_mut().zip(x).for_each(|(a, b)| *a += b / casos.len() as f64);
    }
    println!("{:<38} |      {:>7.3}{:>8.3}{:>8.3}{:>8.3}", "media", s[0], s[1], s[2], s[3]);

    // Estructuras: cada parámetro que el DWARF dice que apunta a una estructura.
    println!("\n{:<20}{:>7} | {:>7}{:>7}{:>7} | sola: {:>6}{:>7} | {:>6}{:>7}", "estructuras", "parám.", "precis", "exh.acc", "exh.tot", "precis", "exh.acc", "ARI", "ARI1");
    let mut s = [0f64; 7];
    for c in &casos {
        let i = Indice::nuevo(&c.m.unidades[0], 0);
        let t = tipos::tipos(&i, &vec![true; i.f.len()], &mut vec![]);
        let de: BTreeMap<(u64, u16), usize> = t.iter().enumerate().flat_map(|(k, t)| t.usos.iter().filter_map(move |(r, p)| match p { Papel::Parametro(p) => Some(((r.dir, *p), k)), _ => None })).collect();
        let mut n = [0u64; 7]; // aciertos, vistos, reales; sola: aciertos, vistos; alcanzables, aciertos por tipo
        let (mut a, mut b, mut a1) = (vec![], vec![], vec![]);
        let mut num = BTreeMap::new();
        // Campos reales a los que el programa accede desde alguna función, por estructura: lo máximo alcanzable.
        let mut alc: BTreeMap<&str, std::collections::BTreeSet<(u64, u8)>> = BTreeMap::new();
        let mut par = vec![];
        for f in &i.f {
            for (p, s) in c.v.func.get(&f.dir).map(|r| &r.params).into_iter().flatten() {
                let Some(real) = c.v.tipos.get(s) else { continue };
                let v = f.valores.iter().position(|o| *o == material::OrigenValor::Parametro(*p));
                let solo: std::collections::BTreeSet<(u64, u8)> = f.accesos.iter().filter(|a| Some(a.v as usize) == v && a.desp >= 0 && a.ancho <= 8).map(|a| (a.desp as u64, a.ancho)).collect();
                if v.is_none() { continue }
                alc.entry(s).or_default().extend(solo.intersection(real));
                par.push((f.dir, *p, s.as_str(), solo));
            }
        }
        for (d, p, s, solo) in &par {
            let real = &c.v.tipos[*s];
            let k = de.get(&(*d, *p));
            let vis: std::collections::BTreeSet<(u64, u8)> = k.map_or_else(|| solo.clone(), |k| t[*k].campos.iter().map(|c| (c.desp, c.ancho)).collect());
            if solo.is_empty() && k.is_none() { continue }
            n[0] += vis.intersection(real).count() as u64;
            n[1] += vis.len() as u64;
            n[2] += real.len() as u64;
            n[3] += solo.intersection(real).count() as u64;
            n[4] += solo.len() as u64;
            n[5] += alc[s].len() as u64;
            n[6] += vis.intersection(&alc[s]).count() as u64;
            let x = num.len() as u32;
            a.push(*num.entry(*s).or_insert(x));
            b.push(k.map_or(1_000_000 + b.len() as u32, |k| *k as u32));
            a1.push(a1.len() as u32);
        }
        let q = |a: u64, b: u64| a as f64 / b.max(1) as f64;
        let x = [q(n[0], n[1]), q(n[6], n[5]), q(n[0], n[2]), q(n[3], n[4]), q(n[3], n[5]), rand_ajustado(&a, &b), rand_ajustado(&a, &vec![0; a.len()])];
        println!("{:<20}{:>7} | {:>7.3}{:>7.3}{:>7.3} |      {:>7.3}{:>7.3} | {:>6.3}{:>7.3}", c.nombre, a.len(), x[0], x[1], x[2], x[3], x[4], x[5], x[6]);
        if std::env::var("VER").is_ok() {
            // Los tipos que más mezclan.
            let mut g: BTreeMap<u32, BTreeMap<u32, u32>> = BTreeMap::new();
            a.iter().zip(&b).for_each(|(a, b)| *g.entry(*b).or_default().entry(*a).or_default() += 1);
            let nom: BTreeMap<u32, &str> = num.iter().map(|x| (*x.1, *x.0)).collect();
            let mut g: Vec<_> = g.into_iter().map(|(k, v)| (v.values().sum::<u32>(), k, v)).collect();
            g.sort_by(|a, b| b.0.cmp(&a.0));
            for (n, k, v) in g.iter().take(6) { println!("    {n} {} campos {}: {:?}", t.get(*k as usize).map_or("-", |t| &t.nombre), t.get(*k as usize).map_or(0, |t| t.campos.len()), v.iter().map(|(a, n)| (nom[a], *n)).collect::<Vec<_>>()) }
        }
        s.iter_mut().zip(x).for_each(|(a, b)| *a += b / casos.len() as f64);
    }
    println!("{:<27} | {:>7.3}{:>7.3}{:>7.3} |      {:>7.3}{:>7.3} | {:>6.3}{:>7.3}", "media", s[0], s[1], s[2], s[3], s[4], s[5], s[6]);

    // Nombres propuestos frente a los símbolos, y separación de bibliotecas frente a las unidades con DWARF.
    println!("\n{:<20}{:>10}{:>10}{:>10}{:>10} | {:>8}{:>8}{:>8}", "nombres", "deducidos", "exactos", "propuest.", "exactos", "bib.real", "precis", "exhaus");
    for c in &casos {
        let p = reconstruir(&c.m, &Opciones { archivos: false, ..Default::default() });
        let mut n = [0; 4];
        for r in &p.renombres {
            // Los nombres descriptivos (método n, envoltorio...) no pretenden ser el original.
            let Some(f) = c.v.func.get(&r.de.dir) else { continue };
            let k = if r.certeza == Certeza::Propuesto { 2 } else { 0 };
            if ["atiende_", "envuelve_", "usa_", "lee_campo", "pone_campo", "principal"].iter().any(|p| r.ahora.starts_with(p)) || r.ahora.contains("_metodo_") { continue }
            n[k] += 1;
            let b = r.ahora.trim_end_matches(|c: char| c.is_ascii_digit()).trim_end_matches('_');
            let real = f.nombre.split('.').next().unwrap();
            let bien = real == r.ahora || real == b || r.ahora.split('_').filter(|x| !x.is_empty()).all(|x| real.starts_with("_Z") && real.contains(x));
            n[k + 1] += bien as i32;
            if std::env::var("VER").is_ok() { println!("    {} {} -> {}", if bien { "bien" } else { "MAL " }, real, r.ahora) }
        }
        let mut b = [0u32; 3];
        for x in &p.modulos { for d in &x.funciones {
            let (nuestra, real) = (matches!(x.origen, Origen::Biblioteca | Origen::Arranque), !c.v.func.contains_key(d));
            b[0] += (nuestra && real) as u32;
            b[1] += nuestra as u32;
            b[2] += real as u32;
        } }
        println!("{:<20}{:>10}{:>10}{:>10}{:>10} | {:>8}{:>8.3}{:>8.3}", c.nombre, n[0], n[1], n[2], n[3], b[2], b[0] as f64 / b[1].max(1) as f64, b[0] as f64 / b[2].max(1) as f64);
    }
}

/// Repite el material en otras direcciones hasta 50.000 funciones y cronometra.
fn escala(casos: &[Caso]) {
    use material::*;
    for c in casos {
        let b = &c.m.unidades[0];
        let mut u = Unidad { funciones: vec![], punteros: vec![], secciones: vec![], cadenas: vec![], ..b.clone() };
        for k in 0..50_000u64.div_ceil(b.funciones.len() as u64) {
            let m = |d: &mut u64| *d += k << 32;
            let val = |v: &mut Valor| if let Valor::Dato(d) | Valor::Funcion(d) = v { *d += k << 32 };
            for f in &b.funciones {
                let mut f = f.clone();
                m(&mut f.dir);
                f.nombre = format!("fun_{:x}", f.dir);
                f.datos.iter_mut().for_each(|d| m(&mut d.dir));
                f.cadenas.iter_mut().for_each(m);
                f.retornos.iter_mut().for_each(val);
                f.accesos.iter_mut().for_each(|a| val(&mut a.guarda));
                f.texto = format!("uint64_t {}(uint64_t p0)\n{{\n", f.nombre);
                for l in &mut f.llamadas {
                    l.args.iter_mut().for_each(val);
                    if let Destino::Funcion(d) = &mut l.a { m(d); f.texto += &format!("    p0 += fun_{d:x}(p0);\n"); }
                }
                f.accesos.iter().for_each(|a| f.texto += &format!("    *(uint64_t *)(p0 + {}) = p0;\n", a.desp));
                f.texto += "    return p0;\n}\n";
                for o in &mut f.valores {
                    match o { OrigenValor::CargaGlobal(d) | OrigenValor::DirGlobal(d) => m(d), OrigenValor::Mezcla(v) => v.iter_mut().for_each(val), _ => {} }
                }
                u.funciones.push(f);
            }
            u.punteros.extend(b.punteros.iter().map(|x| (x.0 + (k << 32), x.1 + (k << 32))));
            u.secciones.extend(b.secciones.iter().map(|s| Seccion { dir: s.dir + (k << 32), ..s.clone() }));
            u.cadenas.extend(b.cadenas.iter().map(|s| Cadena { dir: s.dir + (k << 32), ..s.clone() }));
        }
        let (n, ac) = (u.funciones.len(), u.funciones.iter().map(|f| f.accesos.len()).sum::<usize>());
        let t = std::time::Instant::now();
        let p = reconstruir(&Material { nombre: "escala".into(), unidades: vec![u] }, &Opciones::default());
        println!("{}: {n} funciones, {ac} accesos: {:.2?}; {} módulos, {} tipos, {} conclusiones", c.nombre, t.elapsed(), p.modulos.len(), p.tipos.len(), p.conclusiones.len());
        p.notas.iter().for_each(|n| println!("  {n}"));
    }
}
