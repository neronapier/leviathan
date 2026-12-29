//! Etapa 4 (propósito y nombres): qué hace cada función, según lo que llama, las cadenas y constantes que usa y su forma.
use crate::grafo::Indice;
use crate::material::*;
use crate::origen::Origenes;
use crate::proyecto::*;
use crate::texto::{a_nombre, es_nombre};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// Función importada -> para qué sirve.
const USOS: &[(&str, &str)] = &[
    ("archivos", "open open64 openat creat fopen fopen64 fdopen freopen fclose fread fwrite fseek fseeko ftell ftello rewind lseek lseek64 stat stat64 fstat lstat unlink remove rename mkdir rmdir opendir readdir closedir access chmod chown truncate ftruncate realpath readlink symlink link utime utimes CreateFileA CreateFileW ReadFile WriteFile DeleteFileW DeleteFileA CopyFileW MoveFileW FindFirstFileW FindNextFileW GetFileSize SetFilePointer GetFileAttributesW CreateDirectoryW"),
    ("red", "socket connect bind listen accept accept4 send sendto sendmsg recv recvfrom recvmsg getaddrinfo gethostbyname inet_pton inet_ntop inet_addr htons setsockopt getsockopt shutdown WSAStartup WSASocketW InternetOpenA InternetOpenW InternetOpenUrlW HttpSendRequestW WinHttpOpen WinHttpSendRequest curl_easy_perform curl_easy_init"),
    ("procesos", "fork vfork execve execv execvp execl execlp posix_spawn posix_spawnp waitpid wait kill popen system CreateProcessW CreateProcessA OpenProcess TerminateProcess ShellExecuteW ptrace pipe pipe2"),
    ("hilos", "pthread_create pthread_join pthread_mutex_lock pthread_mutex_unlock pthread_mutex_init pthread_cond_wait pthread_cond_signal pthread_cond_broadcast sem_wait sem_post CreateThread WaitForSingleObject EnterCriticalSection LeaveCriticalSection InitializeCriticalSection"),
    ("tiempo", "time gettimeofday clock_gettime clock localtime localtime_r gmtime gmtime_r mktime strftime nanosleep usleep sleep GetSystemTime GetTickCount QueryPerformanceCounter Sleep"),
    ("criptografia", "EVP_EncryptInit_ex EVP_DecryptInit_ex EVP_DigestInit_ex EVP_DigestUpdate SHA256_Update MD5_Update AES_encrypt RAND_bytes SSL_new SSL_connect SSL_read SSL_write BCryptEncrypt BCryptDecrypt CryptEncrypt CryptDecrypt CryptHashData BCryptGenRandom getrandom"),
    ("registro_windows", "RegOpenKeyExA RegOpenKeyExW RegQueryValueExA RegQueryValueExW RegSetValueExA RegSetValueExW RegCreateKeyExW RegCloseKey RegDeleteKeyW"),
    ("ventanas", "CreateWindowExA CreateWindowExW DefWindowProcW DefWindowProcA RegisterClassExW GetMessageW DispatchMessageW MessageBoxA MessageBoxW XOpenDisplay XCreateWindow gtk_init gtk_window_new SDL_CreateWindow glfwCreateWindow"),
    ("carga_dinamica", "dlopen dlsym dlclose dlerror LoadLibraryA LoadLibraryW GetProcAddress FreeLibrary"),
    ("senales", "signal sigaction raise sigprocmask setjmp longjmp _setjmp __sigsetjmp siglongjmp"),
    ("consola", "printf puts putchar __printf_chk scanf __isoc99_scanf getchar gets readline add_history tcgetattr tcsetattr isatty ioctl"),
    ("compresion", "deflate inflate deflateInit_ inflateInit_ compress uncompress BZ2_bzCompress BZ2_bzDecompress ZSTD_compress ZSTD_decompress LZ4_compress_default"),
    ("matematicas", "sin cos tan asin acos atan atan2 sinh cosh tanh exp log log10 log2 pow fmod sinf cosf atan2f powf"),
    ("base_de_datos", "sqlite3_open sqlite3_open_v2 sqlite3_exec sqlite3_prepare_v2 sqlite3_step mysql_real_connect mysql_query PQconnectdb PQexec"),
];

/// (nombre, constantes que lo delatan, cuántas hacen falta, qué es)
const ALGORITMOS: &[(&str, &[u64], usize, &str)] = &[
    ("sha256", &[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19], 4, "valores iniciales de SHA-256"),
    ("sha512", &[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1], 2, "valores iniciales de SHA-512"),
    ("sha1", &[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0], 5, "valores iniciales de SHA-1"),
    ("sha1", &[0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xca62c1d6, 0x70e44324, 0x359d3e2a], 3, "constantes de ronda de SHA-1"),
    ("md5", &[0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a], 3, "constantes de ronda de MD5"),
    ("resumen_md4_md5_sha1", &[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476], 4, "valores iniciales comunes a MD4, MD5 y SHA-1"),
    ("crc32", &[0xedb88320], 1, "polinomio reflejado de CRC-32"),
    ("crc32", &[0x04c11db7], 1, "polinomio de CRC-32"),
    ("crc32c", &[0x82f63b78], 1, "polinomio de CRC-32C"),
    ("adler32", &[65521, 5552], 2, "módulo y bloque de Adler-32"),
    ("xxh32", &[0x9e3779b1, 0x85ebca77, 0xc2b2ae3d, 0x27d4eb2f, 0x165667b1], 2, "primos de xxHash32"),
    ("xxh64", &[0x9e3779b185ebca87, 0xc2b2ae3d27d4eb4f, 0x165667b19e3779f9, 0x85ebca77c2b2ae63, 0x27d4eb2f165667c5], 2, "primos de xxHash64"),
    ("murmur3", &[0xcc9e2d51, 0x1b873593], 2, "multiplicadores de MurmurHash3"),
    ("murmur2_64", &[0xc6a4a7935bd1e995], 1, "multiplicador de MurmurHash64A"),
    ("fnv1", &[0x01000193, 0x811c9dc5], 2, "primo y base de FNV de 32 bits"),
    ("fnv1", &[0x100000001b3, 0xcbf29ce484222325], 1, "primo o base de FNV de 64 bits"),
    ("mersenne_twister", &[0x9908b0df, 0x9d2c5680, 0xefc60000, 0x6c078965], 2, "constantes de MT19937"),
    ("splitmix64", &[0xbf58476d1ce4e5b9, 0x94d049bb133111eb], 2, "multiplicadores de SplitMix64"),
    ("rand_lineal", &[1103515245, 12345], 2, "generador lineal de la norma de C"),
    ("chacha20", &[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574], 3, "«expand 32-byte k» de ChaCha20 o Salsa20"),
];
/// Formatos por su número mágico: solo indican con qué datos trabaja.
const MAGICOS: &[(u64, &str)] = &[
    (0x184d2204, "tramas LZ4"), (0xfd2fb528, "tramas Zstandard"), (0x04034b50, "archivos ZIP"), (0x02014b50, "directorio de ZIP"), (0x06054b50, "final de ZIP"), (0x464c457f, "ejecutables ELF"),
    (0xfeedfacf, "ejecutables Mach-O"), (0x00004550, "ejecutables PE"), (0xcafebabe, "clases de Java o Mach-O universal"), (0x474e5089, "imágenes PNG"), (0x46464952, "contenedores RIFF"), (0x21726152, "archivos RAR"),
];
/// Comienzo de tablas conocidas.
const TABLAS: &[(&str, &[u8], &str)] = &[
    ("aes", &[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01], "caja S de AES"),
    ("aes", &[0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40], "caja S inversa de AES"),
    ("crc32", &[0, 0, 0, 0, 0x96, 0x30, 0x07, 0x77, 0x2c, 0x61, 0x0e, 0xee], "tabla de CRC-32"),
    ("sha256", &[0x98, 0x2f, 0x8a, 0x42, 0x91, 0x44, 0x37, 0x71, 0xcf, 0xfb, 0xc0, 0xb5], "constantes de ronda de SHA-256"),
    ("blowfish", &[0x88, 0x6a, 0x3f, 0x24, 0xd3, 0x08, 0xa3, 0x85], "subclaves iniciales de Blowfish"),
    ("base64", b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", "alfabeto de Base64"),
];

#[derive(Clone, Debug)]
pub struct Nombre {
    pub texto: String,
    pub certeza: Certeza,
    pub evidencia: Evidencia,
}
#[derive(Default, Debug)]
pub struct Sentido {
    pub propositos: Vec<(String, Certeza, Vec<Evidencia>)>,
    pub nombre: Option<Nombre>,
    /// Usos de importaciones, por posición en `USOS`.
    pub usos: Vec<u8>,
    pub algoritmo: Option<&'static str>,
}
pub fn categoria(k: u8) -> &'static str {
    USOS[k as usize].0
}

/// Nombre de función dentro de lo que el compilador escribe en una aserción (`void Clase::metodo(int)`).
fn de_firma(s: &str) -> Option<String> {
    let s = s.split('(').next()?.trim();
    let s = s.rsplit([' ', '*', '&']).next()?;
    if s.contains(['<', '>', '{']) || s.len() < 2 { return None }
    let n = s.replace("::", "_");
    es_nombre(&n).then_some(n)
}

/// Palabra con aspecto de nombre de función al principio de un mensaje: `abre_archivo: no existe`, `leer_todo() falló`.
fn de_mensaje(s: &str) -> Option<&str> {
    let n = s.bytes().take_while(|c| c.is_ascii_alphanumeric() || *c == b'_').count();
    let (a, r) = s.split_at(n);
    let doble = a.trim_matches('_').contains('_') || a.bytes().skip(1).any(|c| c.is_ascii_uppercase()) && a.bytes().any(|c| c.is_ascii_lowercase());
    let sigue = r.strip_prefix("()").unwrap_or(r);
    (n >= 5 && doble && (r.starts_with("()") || sigue.starts_with(": ")) && es_nombre(a)).then_some(a)
}

pub fn interpretar(i: &Indice, o: &Origenes, tipos: &[Tipo]) -> Vec<Sentido> {
    let uso_de: FxHashMap<&str, u8> = USOS.iter().enumerate().flat_map(|(k, u)| u.1.split(' ').map(move |n| (n, k as u8))).collect();
    let mut quien: FxHashMap<u64, u32> = FxHashMap::default();
    i.f.iter().flat_map(|f| &f.cadenas).for_each(|c| *quien.entry(*c).or_default() += 1);
    let mut bytes: Vec<&Dato> = i.u.datos.iter().filter(|d| !d.bytes.is_empty()).collect();
    bytes.sort_by_key(|d| d.dir);
    // Tablas {nombre, función} con al menos dos filas al mismo paso.
    let mut ptr = i.u.punteros.clone();
    ptr.par_sort_unstable();
    let filas: Vec<(u64, &str, u64)> = ptr.windows(2).filter(|w| w[1].0 - w[0].0 == 8 && i.pos.contains_key(&w[1].1)).filter_map(|w| Some((w[0].0, *i.cadena.get(&w[0].1)?, w[1].1))).collect();
    let mut registro: FxHashMap<u64, Option<(u64, &str)>> = FxHashMap::default();
    for (k, x) in filas.iter().enumerate() {
        let paso = |a: usize, b: usize| filas.get(b).zip(filas.get(a)).map(|(b, a)| b.0 - a.0).filter(|d| *d <= 64);
        let (antes, tras) = (k.checked_sub(1).and_then(|a| paso(a, k)), paso(k, k + 1));
        if antes.or(tras).is_none() || x.1.len() > 40 || a_nombre(x.1).is_empty() { continue }
        // Con dos nombres distintos no se elige.
        registro.entry(x.2).and_modify(|e| if e.is_some_and(|e| e.1 != x.1) { *e = None }).or_insert(Some((x.0, x.1)));
    }
    let mut metodo: FxHashMap<u64, Option<(u32, usize)>> = FxHashMap::default();
    for (k, t) in tipos.iter().enumerate() {
        for (j, m) in t.metodos.iter().enumerate() { metodo.entry(*m).and_modify(|e| *e = None).or_insert(Some((k as u32, j))); }
    }
    let mut r: Vec<Sentido> = i.f.par_iter().enumerate().map(|(k, f)| {
        let mut s = Sentido::default();
        if matches!(o.de[k], Origen::Biblioteca | Origen::Arranque) { return s }
        let pon = |s: &mut Sentido, n: String, c: Certeza, e: Evidencia| if s.nombre.as_ref().is_none_or(|x| x.certeza > c) && !n.is_empty() { s.nombre = Some(Nombre { texto: n, certeza: c, evidencia: e }) };
        // Aserciones: el compilador escribió el nombre de la función.
        let mut nom: Vec<(String, u64)> = f.llamadas.iter().filter_map(|l| {
            let a = match i.importa(l)? { "__assert_fail" => 3, "__assert_rtn" => 0, "__assert_func" | "__assert_c99" => 2, _ => return None };
            let Valor::Dato(d) = l.args.get(a)? else { return None };
            Some((de_firma(i.cadena.get(d)?)?, l.sitio))
        }).collect();
        nom.sort();
        nom.dedup_by(|a, b| a.0 == b.0);
        match &nom[..] {
            // Una sola no basta para deducirlo: el compilador pudo integrar aquí la función que la contiene.
            [(n, d)] => pon(&mut s, n.clone(), Certeza::Propuesto, Evidencia::en(*d, format!("su aserción declara la función «{n}», que podría estar integrada en esta"))),
            [] => {}
            v => s.propositos.push((format!("integra código de varias funciones: {}", v.iter().take(6).map(|x| x.0.as_str()).collect::<Vec<_>>().join(", ")), Certeza::Deducido, v.iter().take(3).map(|x| Evidencia::en(x.1, format!("aserción de «{}»", x.0))).collect())),
        }
        if let Some(Some((d, n))) = registro.get(&f.dir) {
            s.propositos.push((format!("atiende «{n}»"), Certeza::Deducido, vec![Evidencia::en(*d, format!("una tabla la asocia al texto «{n}»"))]));
            pon(&mut s, format!("atiende_{}", a_nombre(n)), Certeza::Deducido, Evidencia::en(*d, format!("una tabla la asocia al texto «{n}»")));
        }
        let mut men: Vec<(&str, u64)> = f.cadenas.iter().filter(|c| quien[c] == 1).filter_map(|c| Some((de_mensaje(i.cadena.get(c)?)?, *c))).collect();
        men.sort_unstable();
        men.dedup_by_key(|x| x.0);
        if let [(n, d)] = men[..] { pon(&mut s, n.into(), Certeza::Propuesto, Evidencia::en(d, format!("solo ella usa un mensaje que empieza por «{n}»"))) }
        // Algoritmos por constantes y tablas.
        for (n, cs, min, que) in ALGORITMOS {
            let v: Vec<u64> = cs.iter().copied().filter(|c| f.constantes.contains(c)).collect();
            if v.len() >= *min && s.algoritmo != Some(n) && !(s.algoritmo == Some("sha1") && *n == "resumen_md4_md5_sha1") {
                let ev = vec![Evidencia::en(f.dir, format!("usa {}: {}", que, v.iter().take(4).map(|x| format!("{x:#x}")).collect::<Vec<_>>().join(", ")))];
                s.algoritmo = s.algoritmo.or(Some(n));
                s.propositos.push((format!("algoritmo {n}"), if v.len() >= 2 { Certeza::Deducido } else { Certeza::Propuesto }, ev));
            }
        }
        for d in &f.datos {
            let Ok(x) = bytes.binary_search_by_key(&d.dir, |b| b.dir) else { continue };
            if let Some((n, _, que)) = TABLAS.iter().find(|t| bytes[x].bytes.starts_with(t.1)) && s.algoritmo != Some(n) {
                s.algoritmo = s.algoritmo.or(Some(n));
                s.propositos.push((format!("algoritmo {n}"), Certeza::Deducido, vec![Evidencia::en(d.dir, format!("consulta la {que}"))]));
            }
        }
        if let Some(n) = s.algoritmo { let e = s.propositos.last().map(|p| p.2[0].clone()).unwrap_or(Evidencia::en(f.dir, n)); pon(&mut s, format!("usa_{n}"), Certeza::Propuesto, e) }
        for (c, que) in MAGICOS { if f.constantes.contains(c) { s.propositos.push((format!("trata {que}"), Certeza::Propuesto, vec![Evidencia::en(f.dir, format!("usa el número {c:#010x}"))])) } }
        // Usos de importaciones.
        let mut por: std::collections::BTreeMap<u8, Vec<(&str, u64)>> = Default::default();
        for l in &f.llamadas {
            if let Some(n) = i.importa(l) && let Some(c) = uso_de.get(n) { por.entry(*c).or_default().push((n, l.sitio)) }
        }
        for (c, mut v) in por {
            s.usos.push(c);
            v.sort_unstable();
            v.dedup_by_key(|x| x.0);
            s.propositos.push((format!("usa {}", categoria(c).replace('_', " ")), Certeza::Hecho, v.iter().take(3).map(|(n, d)| Evidencia::en(*d, format!("llama a {n}"))).collect()));
        }
        if f.cadenas.iter().filter_map(|c| i.cadena.get(c)).any(|c| ["usage:", "uso:", "usage "].iter().any(|p| c.trim_start().get(..p.len()).is_some_and(|x| x.eq_ignore_ascii_case(p)))) {
            s.propositos.push(("muestra la ayuda de la línea de órdenes".into(), Certeza::Propuesto, vec![Evidencia::en(f.dir, "usa una cadena que empieza por «usage»")]));
        }
        // Forma.
        if f.tam > 0 && f.tam <= 48 && f.casos.is_empty() {
            match (&f.llamadas[..], &f.accesos[..]) {
                ([l], []) if f.cadenas.is_empty() && f.datos.is_empty() => if let Some(n) = i.importa(l) {
                    s.propositos.push((format!("envoltorio de {n}"), Certeza::Deducido, vec![Evidencia::en(l.sitio, "es lo único que llama")]));
                    pon(&mut s, format!("envuelve_{}", a_nombre(n)), Certeza::Propuesto, Evidencia::en(l.sitio, format!("solo llama a {n}")));
                },
                ([], [a]) if f.tam <= 16 && matches!(f.valores.get(a.v as usize), Some(OrigenValor::Parametro(0))) && a.escala.is_none() && f.datos.is_empty() => {
                    let (q, n) = if a.escribe { ("escribe", "pone") } else { ("lee", "lee") };
                    s.propositos.push((format!("solo {q} el campo +{:#x}", a.desp), Certeza::Deducido, vec![Evidencia::en(f.dir, "es su único acceso a memoria")]));
                    if a.desp >= 0 { pon(&mut s, format!("{n}_campo_{:x}", a.desp), Certeza::Propuesto, Evidencia::en(f.dir, "es su único acceso a memoria")) }
                }
                _ => {}
            }
        }
        if let Some(Some((t, j))) = metodo.get(&f.dir) {
            let t = &tipos[*t as usize];
            let e = Evidencia::en(f.dir, format!("está en la tabla virtual de {}", t.nombre));
            s.propositos.push((format!("método virtual de {}", t.nombre), Certeza::Deducido, vec![e.clone()]));
            pon(&mut s, format!("{}_metodo_{j}", t.nombre), Certeza::Propuesto, e);
        }
        s
    }).collect();
    if let Some(p) = i.posicion(i.u.principal) {
        let e = Evidencia::en(i.f[p as usize].dir, "el arranque le cede el control");
        r[p as usize].propositos.insert(0, ("función principal".into(), Certeza::Deducido, vec![e.clone()]));
        r[p as usize].nombre = Some(Nombre { texto: "principal".into(), certeza: Certeza::Deducido, evidencia: e });
    }
    r
}
