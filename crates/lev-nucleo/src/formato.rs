//! Qué argumentos pide un formato de `printf` o de `scanf`.
use crate::func::Entorno;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pide {
    Entero,
    /// Entero de 64 bits en todos los sistemas: en los de 32 ocupa dos sitios.
    Doble,
    Real,
    /// `long double`: va en la pila aunque queden registros.
    Largo,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Familia {
    Imprime,
    Lee,
}
/// La familia de una función de la biblioteca de C cuyo último parámetro fijo es un formato.
pub fn familia(nombre: &str) -> Option<Familia> {
    let n = nombre.trim_start_matches('_');
    if n.contains("scanf") {
        Some(Familia::Lee)
    } else if n.contains("printf") || matches!(n, "syslog" | "syslog_chk" | "err" | "errx" | "warn" | "warnx" | "error") {
        Some(Familia::Imprime)
    } else {
        None
    }
}
/// Cadena constante del programa, si lo es y no es enorme.
pub fn cadena(e: &dyn Entorno, d: u64) -> Option<Vec<u8>> {
    let mut v = vec![];
    while v.len() < 1 << 14 {
        match e.constante(d.checked_add(v.len() as u64)?, 8)? as u8 {
            0 => return Some(v),
            b => v.push(b),
        }
    }
    None
}
/// ¿Es solo texto corriente? Cada programa puede tener su lenguaje de formatos, con `$`, `@` o `{}` por huecos: cualquier
/// signo que no sea de puntuación podría ser uno.
pub fn sin_huecos(f: &[u8]) -> bool {
    !f.is_empty() && f.iter().all(|c| c.is_ascii_alphanumeric() || *c >= 0x80 || b" \t\n.,:;'\"()-/!_".contains(c))
}
/// Los argumentos que consume, en orden. `None` si hay algo que no se entiende: entonces no se sabe nada.
pub fn argumentos(f: &[u8], familia: Familia) -> Option<Vec<Pide>> {
    let (mut v, mut i) = (vec![], 0);
    while i < f.len() {
        i += 1;
        if f[i - 1] != b'%' {
            continue;
        }
        if f.get(i) == Some(&b'%') {
            i += 1;
            continue;
        }
        let ini = i;
        let cifras = |i: &mut usize| while f.get(*i).is_some_and(u8::is_ascii_digit) { *i += 1 };
        let mut guarda = true;
        if familia == Familia::Lee {
            if f.get(i) == Some(&b'*') { guarda = false; i += 1 }
            cifras(&mut i);
        } else {
            while f.get(i).is_some_and(|c| b"-+ #0'I".contains(c)) { i += 1 }
            for punto in [false, true] {
                if punto && f.get(i) != Some(&b'.') { break }
                i += punto as usize;
                if f.get(i) == Some(&b'*') { v.push(Pide::Entero); i += 1 } else { cifras(&mut i) }
            }
        }
        // Los posicionales (`%2$d`) pueden repetir u omitir argumentos.
        if f[ini..i].iter().any(|c| *c == b'$') || f.get(i) == Some(&b'$') { return None }
        let mut largo = false;
        // `%I64d` de Windows; la marca `I` ya se ha saltado.
        let mut doble = f[ini..i].ends_with(b"I64");
        while let Some(c) = f.get(i).filter(|c| b"hlLqjztwm".contains(c)) {
            // Sin conversión que lo acompañe, `%m` es el texto de `errno`.
            if *c == b'm' && familia == Familia::Imprime { break }
            largo |= *c == b'L';
            doble |= b"qjL".contains(c) || *c == b'l' && f[i - 1] == b'l';
            i += 1;
        }
        let c = *f.get(i)?;
        i += 1;
        let real = b"aAeEfFgG".contains(&c);
        match familia {
            Familia::Imprime => match c {
                b'm' => {}
                _ if real => v.push(if largo { Pide::Largo } else { Pide::Real }),
                b'd' | b'i' | b'u' | b'o' | b'x' | b'X' | b'c' | b'C' | b's' | b'S' | b'p' | b'n' | b'b' | b'B' => v.push(if doble && !b"cCsSpn".contains(&c) { Pide::Doble } else { Pide::Entero }),
                _ => return None,
            },
            Familia::Lee => {
                if c == b'[' {
                    if f.get(i) == Some(&b'^') { i += 1 }
                    // Un corchete justo al principio es uno de los caracteres.
                    if f.get(i) == Some(&b']') { i += 1 }
                    while *f.get(i)? != b']' { i += 1 }
                    i += 1;
                } else if !real && !b"diuoxXcCsSpn".contains(&c) {
                    return None;
                }
                if guarda { v.push(Pide::Entero) }
            }
        }
    }
    Some(v)
}

#[cfg(test)]
mod pruebas {
    use super::*;
    #[test]
    fn solo_el_texto_corriente_no_pide_nada() {
        assert!(sin_huecos(b"FOREIGN KEY constraint failed"));
        for t in ["$ must be a number.", "@ expected", "{} de {}", "%s", "", "#1", "~a"] { assert!(!sin_huecos(t.as_bytes()), "{t}") }
    }
    #[test]
    fn cuenta_lo_que_consume_cada_conversion() {
        use Pide::*;
        let p = |t: &str| argumentos(t.as_bytes(), Familia::Imprime);
        assert_eq!(p("sin nada 100 %%"), Some(vec![]));
        assert_eq!(p("%d %5.2f %-*.*s %lu%c"), Some(vec![Entero, Real, Entero, Entero, Entero, Entero, Entero]));
        assert_eq!(p("%Lf %m %.14g %p"), Some(vec![Largo, Real, Entero]));
        assert_eq!(p("%.*Lg"), Some(vec![Entero, Largo]));
        assert_eq!(p("%lld %ld %I64x %jd %llu%hhd"), Some(vec![Doble, Entero, Doble, Doble, Doble, Entero]));
        for t in ["%2$d %1$d", "%", "%k", "a%5", "%y"] { assert_eq!(p(t), None, "{t}") }
        let s = |t: &str| argumentos(t.as_bytes(), Familia::Lee);
        assert_eq!(s("%d %*d %lf %[^]a] %%%c"), Some(vec![Entero; 4]));
        assert_eq!(s("%[]x]%n"), Some(vec![Entero; 2]));
        assert_eq!(s("%[abc"), None);
        assert_eq!(familia("__isoc23_sscanf"), Some(Familia::Lee));
        assert_eq!(familia("__fprintf_chk"), Some(Familia::Imprime));
        assert_eq!(familia("open"), None);
    }
}
