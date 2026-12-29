//! Algoritmos que se reconocen por sus constantes, estén como estén: con signo, partidas en dos mitades o dos juntas en
//! una palabra, sueltas en el código o en una tabla.
use std::collections::BTreeSet;

#[derive(Debug, PartialEq, Eq)]
pub struct Algoritmo {
    pub nombre: &'static str,
    /// Qué es lo que se ha visto.
    pub que: &'static str,
    /// Cómo se puede llamar algo que use esto.
    vale: &'static str,
    /// La primera tiene que estar, y de todas, al menos `faltan`.
    constantes: &'static [u64],
    faltan: usize,
}
const fn a(nombre: &'static str, que: &'static str, vale: &'static str, faltan: usize, constantes: &'static [u64]) -> Algoritmo { Algoritmo { nombre, que, vale, constantes, faltan } }

const ALGORITMOS: &[Algoritmo] = &[
    // De 64 bits: en máquinas de 32 van en dos mitades, y las altas son las de SHA-256.
    a("sha512", "valores iniciales de SHA-512 (y de BLAKE2b)", "sha512 sha2 sha blake2b blake2 blake", 3, &[0xf3bcc908, 0x84caa73b, 0xfe94f82b, 0x5f1d36f1, 0xade682d1, 0x2b3e6c1f]),
    a("sha384", "valores iniciales de SHA-384", "sha384 sha512 sha2 sha", 3, &[0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939]),
    a("sha512", "constantes de ronda de SHA-512", "sha512 sha384 sha2 sha", 3, &[0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc]),
    a("sha256", "valores iniciales de SHA-256 (y de BLAKE2s)", "sha256 sha2 sha blake2s blake2 blake3 blake", 4, &[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]),
    a("sha224", "valores iniciales de SHA-224", "sha224 sha256 sha2 sha", 4, &[0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511]),
    a("sha256", "constantes de ronda de SHA-256", "sha256 sha224 sha2 sha", 3, &[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5]),
    a("sha1", "constantes de ronda de SHA-1", "sha1 sha", 3, &[0xca62c1d6, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc]),
    a("md5", "constantes de ronda de MD5", "md5 md", 3, &[0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a]),
    a("sha1", "valores iniciales de SHA-1 (y de RIPEMD-160)", "sha1 sha ripemd ripemd160 rmd160", 5, &[0xc3d2e1f0, 0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476]),
    a("resumen_md4_md5_sha1", "valores iniciales comunes a MD4, MD5 y SHA-1", "md4 md5 md sha1 sha ripemd ripemd160 rmd160", 4, &[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476]),
    a("aes", "tablas de rondas de AES", "aes aes128 aes192 aes256 rijndael", 2, &[0xc66363a5, 0xf87c7c84, 0xee777799]),
    a("aes", "tablas de rondas de AES", "aes aes128 aes192 aes256 rijndael", 2, &[0xa56363c6, 0x847c7cf8, 0x997777ee]),
    a("aes", "tablas de rondas de AES, para descifrar", "aes aes128 aes192 aes256 rijndael", 2, &[0x51f4a750, 0x7e416553, 0x1a17a4c3]),
    a("crc32", "polinomio reflejado de CRC-32", "crc32 crc", 1, &[0xedb88320]),
    a("crc32", "polinomio de CRC-32", "crc32 crc", 1, &[0x04c11db7]),
    a("crc32", "tabla de CRC-32", "crc32 crc", 3, &[0x77073096, 0xee0e612c, 0x990951ba, 0x076dc419]),
    a("crc32c", "polinomio de CRC-32C", "crc32c crc32 crc", 1, &[0x82f63b78]),
    a("crc64", "polinomio de CRC-64", "crc64 crc", 1, &[0x42f0e1eba9ea3693]),
    a("crc64", "polinomio reflejado de CRC-64", "crc64 crc", 1, &[0xc96c5795d7870f42]),
    a("adler32", "módulo de Adler-32", "adler32 adler", 1, &[65521]),
    a("xxh64", "primos de xxHash64", "xxh64 xxhash64 xxh xxhash", 2, &[0x9e3779b185ebca87, 0xc2b2ae3d27d4eb4f, 0x165667b19e3779f9, 0x85ebca77c2b2ae63, 0x27d4eb2f165667c5]),
    a("xxh32", "primos de xxHash32", "xxh32 xxhash32 xxh xxhash", 2, &[0x9e3779b1, 0x85ebca77, 0xc2b2ae3d, 0x27d4eb2f, 0x165667b1]),
    a("murmur3", "multiplicadores de MurmurHash3", "murmur murmur3 murmurhash murmurhash3", 2, &[0xcc9e2d51, 0x1b873593]),
    a("murmur3", "multiplicadores de MurmurHash3 de 128 bits", "murmur murmur3 murmurhash murmurhash3", 2, &[0x87c37b91114253d5, 0x4cf5ad432745937f]),
    a("murmur2_64", "multiplicador de MurmurHash64A", "murmur murmur2 murmurhash murmurhash2 murmurhash64", 1, &[0xc6a4a7935bd1e995]),
    a("fnv1", "primo y base de FNV de 32 bits", "fnv fnv1 fnv1a", 2, &[0x01000193, 0x811c9dc5]),
    a("fnv1", "base de FNV de 64 bits", "fnv fnv1 fnv1a", 1, &[0xcbf29ce484222325]),
    a("siphash", "«somepseudorandomlygeneratedbytes» de SipHash", "siphash sip", 2, &[0x736f6d6570736575, 0x646f72616e646f6d, 0x6c7967656e657261, 0x7465646279746573]),
    a("chacha20", "«expand 32-byte k» de ChaCha20 o Salsa20", "chacha chacha20 salsa salsa20 xchacha xchacha20 xsalsa20", 3, &[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]),
    a("tea", "suma y paso de TEA, XTEA o XXTEA", "tea xtea xxtea", 2, &[0xc6ef3720, 0x9e3779b9]),
    a("blowfish", "subclaves iniciales de Blowfish", "blowfish bcrypt", 2, &[0x243f6a88, 0x85a308d3, 0x13198a2e]),
    a("mersenne_twister", "constantes de MT19937", "", 2, &[0x9908b0df, 0x9d2c5680, 0xefc60000, 0x6c078965]),
    a("splitmix64", "multiplicadores de SplitMix64", "", 2, &[0xbf58476d1ce4e5b9, 0x94d049bb133111eb]),
    a("rand_lineal", "generador lineal de la norma de C", "", 2, &[1103515245, 12345]),
];
/// Tablas que se reconocen por cómo empiezan. Con valores pequeños, sueltos no dirían nada.
const TABLAS: &[Algoritmo] = &[
    a("aes", "caja S de AES", "aes aes128 aes192 aes256 rijndael", 0, &[0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01]),
    a("aes", "caja S inversa de AES", "aes aes128 aes192 aes256 rijndael", 0, &[0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40]),
    a("des", "permutación inicial de DES", "des 3des tripledes", 0, &[58, 50, 42, 34, 26, 18, 10, 2, 60, 52]),
    a("base64", "alfabeto de Base64", "", 0, &[65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 97, 98]),
    a("deflate", "longitudes de DEFLATE (zlib, gzip)", "", 0, &[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31]),
    a("deflate", "distancias de DEFLATE (zlib, gzip)", "", 0, &[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97]),
    a("deflate", "orden de los códigos de longitud de DEFLATE (zlib, gzip)", "", 0, &[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2]),
    // Cuánto se avanza al copiar un trozo que se pisa a sí mismo. Las dos solo coinciden en los cuatro primeros valores.
    a("lz4", "tabla para copiar solapes al descomprimir LZ4", "", 0, &[0, 1, 2, 1, 0, 4, 4, 4]),
    a("zstd", "tabla para copiar solapes al descomprimir Zstandard", "", 0, &[0, 1, 2, 1, 4, 4, 4, 4]),
];
/// Compresores que se confunden al nombrarlos. Van aparte porque sus nombres solo se desmienten entre ellos: un programa
/// de gzip o de LZ4 también calcula resúmenes, y ahí esas palabras no contradicen nada.
const COMPRESORES: &[(&str, &str)] = &[("deflate", "deflate inflate"), ("lz4", "lz4"), ("zstd", "zstd zstandard")];
fn otro_compresor(v: &[&'static Algoritmo], ps: &[String]) -> Option<&'static str> {
    let suyos: Vec<_> = COMPRESORES.iter().filter(|c| v.iter().any(|a| a.nombre == c.0)).collect();
    if suyos.is_empty() { return None }
    COMPRESORES.iter().filter(|c| !suyos.contains(c)).flat_map(|c| c.1.split(' ')).find(|n| ps.iter().any(|w| w.starts_with(n)))
}

/// Un número y las formas en que un compilador puede haberlo escrito.
fn formas(k: u64) -> impl Iterator<Item = u64> {
    [k, k.wrapping_neg()].into_iter().flat_map(|k| [k, k & 0xffff_ffff, k >> 32])
}
impl Algoritmo {
    /// Cuáles de las suyas hay entre esas.
    pub fn vistas(&self, ks: &[u64]) -> Vec<u64> {
        let hay: BTreeSet<u64> = ks.iter().copied().flat_map(formas).collect();
        self.constantes.iter().copied().filter(|c| esta(&hay, *c)).collect()
    }
}
/// Una de 64 bits puede estar también en dos mitades.
fn esta(hay: &BTreeSet<u64>, c: u64) -> bool { hay.contains(&c) || c >> 32 != 0 && hay.contains(&(c >> 32)) && hay.contains(&(c & 0xffff_ffff)) }
/// Los que delatan unas constantes, cada uno una vez y por lo primero que se le ve.
pub fn en_valores(ks: impl IntoIterator<Item = u64>) -> Vec<&'static Algoritmo> {
    let hay: BTreeSet<u64> = ks.into_iter().flat_map(formas).collect();
    let mut r: Vec<&Algoritmo> = ALGORITMOS.iter().filter(|a| esta(&hay, a.constantes[0]) && a.constantes.iter().filter(|c| esta(&hay, **c)).count() >= a.faltan).collect();
    let tiene = |r: &[&Algoritmo], n: &str| r.iter().any(|a| a.nombre == n);
    // Las mitades de unas son las otras.
    for (de, no) in [("sha512", "sha256"), ("sha384", "sha224"), ("sha1", "resumen_md4_md5_sha1"), ("md5", "resumen_md4_md5_sha1"), ("xxh64", "xxh32")] {
        if tiene(&r, de) { r.retain(|a| a.nombre != no) }
    }
    r
}
/// Los que delata una tabla. Sus valores pueden venir byte a byte.
pub fn en_tabla(v: &[u64]) -> Vec<&'static Algoritmo> {
    let v = &v[..v.len().min(4096)];
    let junta = |n: usize| -> Vec<u64> { v.chunks_exact(n).map(|c| c.iter().rev().fold(0, |a, b| a << 8 | b)).collect() };
    let mut vistas = vec![v.to_vec()];
    if v.iter().all(|x| *x < 256) { vistas.extend([junta(2), junta(4), junta(8)]) }
    let mut r = vec![];
    for x in &vistas {
        r.extend(TABLAS.iter().filter(|t| x.starts_with(t.constantes)));
        r.extend(en_valores(x.iter().copied()));
    }
    unicos(r)
}
pub fn unicos(v: Vec<&'static Algoritmo>) -> Vec<&'static Algoritmo> {
    let mut r: Vec<&Algoritmo> = vec![];
    for a in v { if !r.contains(&a) { r.push(a) } }
    r
}

/// Todas las palabras que nombran un algoritmo de los que se saben reconocer.
fn nombra(w: &str) -> Option<&'static str> {
    // `sha256update` lo nombra; `team`, `shape` y `description` no.
    let suelta = |n: &str| w == n || (n.len() > 3 || matches!(n, "aes" | "crc" | "md5" | "md4" | "fnv")) && w.starts_with(n);
    ALGORITMOS.iter().chain(TABLAS).flat_map(|a| a.vale.split_whitespace()).filter(|n| suelta(n)).max_by_key(|n| n.len())
}
/// El algoritmo que se nombra en un nombre o una frase y que no puede ser, porque las constantes son de otro.
pub fn desmentido(v: &[&'static Algoritmo], texto: &str) -> Option<&'static str> {
    let mut ps: Vec<String> = vec![];
    for w in texto.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| !w.is_empty()) {
        // `sha_256`, «SHA-256».
        match ps.last_mut() {
            Some(p) if w.bytes().all(|b| b.is_ascii_digit()) && p.bytes().all(|b| b.is_ascii_alphabetic()) => p.push_str(w),
            _ => ps.push(w.to_ascii_lowercase()),
        }
    }
    if let Some(n) = otro_compresor(v, &ps) { return Some(n) }
    if v.iter().all(|a| a.vale.is_empty()) { return None }
    ps.iter().filter_map(|w| nombra(w)).find(|n| !v.iter().any(|a| a.vale.split_whitespace().any(|x| x == *n)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nombres(v: Vec<&'static Algoritmo>) -> Vec<&'static str> { v.iter().map(|a| a.nombre).collect() }
    #[test]
    fn se_reconocen_sueltas_juntas_partidas_y_con_signo() {
        // SHA-256: ocho valores en cuatro palabras, tres en negativo.
        let juntas = [0x4498517a95f61999u64.wrapping_neg(), 0x5ab00ac5c3910c8eu64.wrapping_neg(), 0x64fa9773aef1ad81u64.wrapping_neg(), 0x5be0cd191f83d9ab];
        assert_eq!(nombres(en_valores(juntas)), ["sha256"]);
        // Sin aplicarles el signo, que en el C va aparte.
        assert_eq!(nombres(en_valores([0x4498517a95f61999, 0x5ab00ac5c3910c8e])), ["sha256"]);
        assert_eq!(nombres(en_valores([0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1])), ["sha512"]);
        // En 32 bits, por mitades.
        assert_eq!(nombres(en_valores([0x6a09e667, 0xf3bcc908, 0xbb67ae85, 0x84caa73b, 0x3c6ef372, 0xfe94f82b, 0xa54ff53a, 0x5f1d36f1])), ["sha512"]);
        // `a + f - 0x28955b88`.
        assert_eq!(nombres(en_valores([0x28955b88, 0x173848aa, 0x242070db])), ["md5"]);
        assert_eq!(nombres(en_valores([0xefcdab8967452301, 0x1032547698badcfe])), ["resumen_md4_md5_sha1"]);
        assert_eq!(nombres(en_valores([0xefcdab8967452301, 0x1032547698badcfe, 0xc3d2e1f0])), ["sha1"]);
        // Las tres primeras de ronda de SHA-1 son también de RIPEMD-160.
        assert!(en_valores([0x5a827999, 0x6ed9eba1, 0x8f1bbcdc]).is_empty());
        assert!(en_valores([0, 1, 7, 255, 4096, 0x9e3779b9, u64::MAX]).is_empty());
    }
    #[test]
    fn las_tablas_se_reconocen_de_cualquier_ancho() {
        let sbox = [0x63u64, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67];
        assert_eq!(nombres(en_tabla(&sbox)), ["aes"]);
        let k: Vec<u64> = [0x428a2f98u32, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5].iter().flat_map(|k| k.to_le_bytes()).map(u64::from).collect();
        assert_eq!(nombres(en_tabla(&k)), ["sha256"]);
        let l: Vec<u64> = [3u16, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35].iter().flat_map(|k| k.to_le_bytes()).map(u64::from).collect();
        assert_eq!(nombres(en_tabla(&l)), ["deflate"]);
        assert_eq!(nombres(en_tabla(&[0, 0x77073096, 0xee0e612c, 0x990951ba])), ["crc32"]);
        assert!(en_tabla(&[]).is_empty() && en_tabla(&[0; 300]).is_empty() && en_tabla(&[1, 2, 3, 4, 5, 6]).is_empty());
    }
    #[test]
    fn un_nombre_de_otro_algoritmo_se_desmiente() {
        let v = en_valores([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a]);
        for (t, no) in [("compute_sha1", Some("sha1")), ("sha_1_print", Some("sha1")), ("md5_hash", Some("md5")), ("Calcula el SHA-1 de una cadena.", Some("sha1")), ("sha512Update", Some("sha512")),
            ("sha256_print", None), ("print_sha_256", None), ("sha_hash", None), ("blake2s_init", None), ("hash_string", None), ("shape_of_team", None), ("steal", None), ("mdl", None)] {
            assert_eq!(desmentido(&v, t), no, "{t}");
        }
        let lz4 = en_tabla(&[0, 1, 2, 1, 0, 4, 4, 4]);
        let zlib = en_tabla(&[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]);
        assert_eq!((nombres(lz4.clone()), nombres(en_tabla(&[0, 1, 2, 1, 4, 4, 4, 4]))), (vec!["lz4"], vec!["zstd"]));
        for (v, t, no) in [(&lz4, "inflate_block", Some("inflate")), (&lz4, "Descomprime datos DEFLATE.", Some("deflate")), (&lz4, "lz4_decompress", None), (&lz4, "decompress_block", None), (&zlib, "inflate_table", None), (&zlib, "lz4_decode", Some("lz4")),
            // Las tramas de LZ4 llevan un resumen xxHash: que se nombre no es un error.
            (&en_valores([0x9e3779b1, 0x85ebca77]), "lz4_frame", None)] { assert_eq!(desmentido(v, t), no, "{t}") }
        // Sin constantes de nadie, o con las de algo que no se nombra, no se dice nada.
        assert_eq!(desmentido(&[], "md5_hash"), None);
        assert_eq!(desmentido(&en_valores([1103515245, 12345]), "md5_hash"), None);
    }
}
