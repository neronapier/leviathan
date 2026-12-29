//! Lectura de C por piezas, para renombrar sin tocar literales, comentarios ni miembros.
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pieza {
    Nombre,
    /// Tras `.` o `->`, o detrás de `goto`: vive en otro espacio de nombres.
    Ajeno,
    Numero,
    Literal,
    Comentario,
    /// Línea de preprocesador entera.
    Directiva,
    Signo,
}

fn ini(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_' || c == b'$' || c >= 0x80
}
fn sigue(c: u8) -> bool {
    ini(c) || c.is_ascii_digit()
}

/// Piezas en orden; los blancos se omiten. Nunca falla: lo que no se cierra llega hasta el final.
pub fn piezas(t: &str) -> Vec<(Pieza, Range<usize>)> {
    let b = t.as_bytes();
    let mut r: Vec<(Pieza, Range<usize>)> = vec![];
    let mut k = 0;
    let mut principio = true; // de línea, sin contar blancos
    let hasta_linea = |mut k: usize| {
        while k < b.len() && b[k] != b'\n' {
            if b[k] == b'\\' { k += 1 + (b.get(k + 1) == Some(&b'\r')) as usize }
            k += 1;
        }
        k.min(b.len())
    };
    let literal = |mut k: usize| {
        let q = b[k];
        k += 1;
        while k < b.len() && b[k] != q && b[k] != b'\n' {
            if b[k] == b'\\' { k += 1 }
            k += 1;
        }
        (k + 1).min(b.len())
    };
    while k < b.len() {
        let a = k;
        let c = b[k];
        if c == b'\n' { principio = true; k += 1; continue }
        if c.is_ascii_whitespace() { k += 1; continue }
        let p = if c == b'/' && b.get(k + 1) == Some(&b'/') {
            k = hasta_linea(k);
            Pieza::Comentario
        } else if c == b'/' && b.get(k + 1) == Some(&b'*') {
            k = b[k + 2..].windows(2).position(|w| w == b"*/").map_or(b.len(), |x| k + x + 4);
            Pieza::Comentario
        } else if c == b'#' && principio {
            k = hasta_linea(k);
            Pieza::Directiva
        } else if c == b'"' || c == b'\'' {
            k = literal(k);
            Pieza::Literal
        } else if ini(c) {
            while k < b.len() && sigue(b[k]) { k += 1 }
            let n = &t[a..k];
            match b.get(k) {
                // R"x(...)x"
                Some(b'"') if matches!(n, "R" | "LR" | "uR" | "UR" | "u8R") => {
                    let d = b[k + 1..].iter().position(|c| *c == b'(').filter(|d| *d <= 16);
                    k = match d {
                        Some(d) => {
                            let fin = [b")", &b[k + 1..k + 1 + d], b"\""].concat();
                            b[k..].windows(fin.len()).position(|w| w == fin).map_or(b.len(), |x| k + x + fin.len())
                        }
                        None => literal(k),
                    };
                    Pieza::Literal
                }
                Some(b'"' | b'\'') if matches!(n, "L" | "u" | "U" | "u8") => { k = literal(k); Pieza::Literal }
                _ => match r.iter().rev().find(|x| x.0 != Pieza::Comentario) {
                    Some((Pieza::Signo, s)) if &t[s.clone()] == "." || &t[s.clone()] == "->" => Pieza::Ajeno,
                    Some((Pieza::Nombre, s)) if &t[s.clone()] == "goto" => Pieza::Ajeno,
                    _ => Pieza::Nombre,
                },
            }
        } else if c.is_ascii_digit() || c == b'.' && b.get(k + 1).is_some_and(|c| c.is_ascii_digit()) {
            while k < b.len() && (sigue(b[k]) || b[k] == b'.' || b[k] == b'\'' && b.get(k + 1).is_some_and(|c| c.is_ascii_alphanumeric()) || matches!(b[k], b'+' | b'-') && matches!(b[k - 1], b'e' | b'E' | b'p' | b'P') && (!t[a..k].starts_with("0x") || matches!(b[k - 1], b'p' | b'P'))) { k += 1 }
            Pieza::Numero
        } else {
            k += if t[a..].starts_with("->") || t[a..].starts_with("...") && { k += 1; true } { 2 } else { 1 };
            Pieza::Signo
        };
        principio = false;
        r.push((p, a..k));
    }
    r
}

/// Cambia nombres; el resto queda igual byte a byte.
pub fn renombrar<'a>(t: &str, m: impl Fn(&str) -> Option<&'a str>) -> String {
    let mut s = String::with_capacity(t.len() + 32);
    let mut k = 0;
    for (p, r) in piezas(t) {
        if p == Pieza::Nombre && let Some(n) = m(&t[r.clone()]) {
            s.push_str(&t[k..r.start]);
            s.push_str(n);
            k = r.end;
        }
    }
    s.push_str(&t[k..]);
    s
}

/// Cabecera de la definición de `nombre`, si el texto es exactamente una función bien cerrada.
pub fn prototipo(t: &str, nombre: &str) -> Option<String> {
    let v = piezas(t);
    let (mut llaves, mut parent) = (0i32, 0i32);
    let mut cab: Option<String> = None;
    let mut s = String::new();
    let mut tiene = false;
    let mut cerrada = false;
    // Definición a la antigua: `int f(a, b) int a; char *b; {`. Su declaración no fija los parámetros.
    let mut antigua: Option<String> = None;
    for (p, r) in v {
        let x = &t[r];
        match p {
            Pieza::Comentario => continue,
            Pieza::Directiva => return None,
            _ if cerrada => return None,
            Pieza::Signo => match x {
                "(" | "[" => parent += 1,
                ")" | "]" => parent -= 1,
                "{" if parent == 0 || cab.is_some() => {
                    if cab.is_none() { let s = std::mem::take(&mut s); cab = Some(antigua.take().unwrap_or(s)) }
                    llaves += 1;
                }
                "}" => {
                    llaves -= 1;
                    if llaves < 0 { return None }
                    cerrada = llaves == 0;
                }
                ";" if cab.is_none() && parent == 0 && (antigua.is_some() || s.rsplit_once(')').is_some_and(|x| !x.1.trim().is_empty())) => {
                    if antigua.is_none() { antigua = s.split_once('(').map(|x| format!("{}()", x.0)) }
                }
                ";" | "=" if cab.is_none() => return None,
                _ => {}
            },
            _ => {}
        }
        if parent < 0 { return None }
        if cab.is_none() {
            tiene |= p == Pieza::Nombre && x == nombre;
            let junta = s.is_empty() || matches!(x, ")" | "," | "[" | "]") || x == "(" || s.ends_with(['(', '*', '[']);
            if !junta { s.push(' ') }
            s.push_str(x);
        }
    }
    cab.filter(|c| cerrada && tiene && parent == 0 && c.contains('('))
}

pub fn es_nombre(s: &str) -> bool {
    s.bytes().next().is_some_and(|c| c.is_ascii_alphabetic() || c == b'_') && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') && !RESERVADAS.contains(&s)
}

/// Convierte un texto en un nombre de C en minúsculas; vacío si no queda nada.
pub fn a_nombre(s: &str) -> String {
    let mut r = String::new();
    for c in s.chars().take(60) {
        let c = match c { 'á' => 'a', 'é' => 'e', 'í' => 'i', 'ó' => 'o', 'ú' => 'u', 'ñ' => 'n', c => c.to_ascii_lowercase() };
        if c.is_ascii_alphanumeric() { r.push(c) } else if !r.ends_with('_') && !r.is_empty() { r.push('_') }
    }
    let r = r.trim_end_matches('_');
    if r.starts_with(|c: char| c.is_ascii_digit()) { format!("n{r}") } else { r.into() }
}

/// Texto que puede ir dentro de un comentario `/* */` de una línea.
pub fn para_comentario(s: &str) -> String {
    s.chars().map(|c| if c.is_control() { ' ' } else { c }).collect::<String>().replace("*/", "* /").replace("/*", "/ *")
}

const RESERVADAS: &[&str] = &[
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register", "restrict",
    "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "bool", "true", "false", "nullptr", "typeof", "constexpr",
    "alignas", "alignof", "thread_local", "static_assert", "asm", "class", "template", "namespace", "new", "delete", "this", "try", "catch", "throw", "using", "virtual", "public", "private",
    "protected", "friend", "operator", "typename", "explicit", "mutable", "export", "and", "or", "not", "xor", "NULL", "EOF", "errno", "stdin", "stdout", "stderr", "main", "environ", "linux", "unix",
];

/// Nombres que declaran las cabeceras habituales de C y POSIX: no se usan para una función propia.
pub fn de_cabecera(s: &str) -> bool {
    const N: &str = " abort abs accept access acos alarm asin assert atan atan2 atexit atof atoi atol basename bind bsearch calloc ceil chdir chmod chown clock close closedir connect copysign cos creat ctime daemon difftime dirname div dup dup2 err errx execl execv execve execvp exit exp fabs fchmod fclose fcntl fdopen feof ferror fflush fgetc fgets fileno floor fmod fopen fork fprintf fputc fputs fread free freopen frexp fscanf fseek fstat fsync ftell ftruncate fwrite getc getchar getcwd getenv geteuid getgid gethostbyname getline getopt getpid getppid gets getuid glob gmtime htonl htons index inet_addr ioctl isalnum isalpha isatty isdigit kill labs ldexp link listen localtime log log10 log2 longjmp lseek lstat madvise malloc memccpy memchr memcmp memcpy memmove memset mkdir mkfifo mknod mktime mmap modf mount mprotect munmap nice ntohl ntohs open opendir pause pclose perror pipe poll popen pow printf putc putchar putenv puts qsort raise rand random read readdir readlink realloc realpath recv recvfrom regcomp regexec remove rename rewind rindex rint rmdir round scanf seekdir select send sendto setbuf setenv setjmp setsid setsockopt setuid shutdown sigaction signal sin sleep socket sprintf sqrt srand srandom sscanf stat strcat strchr strcmp strcpy strdup strerror strftime strlen strncat strncmp strncpy strrchr strstr strtod strtok strtol strtoul symlink sync sysconf syslog system tan time times tmpfile tolower toupper trunc truncate umask umount uname ungetc unlink usleep utime va_list vfork vfprintf vprintf vsprintf wait waitpid warn write y0 y1 yn j0 j1 jn gamma signbit isnan isinf fma fmax fmin step dprintf dirfd ";
    N.contains(&format!(" {s} "))
}
