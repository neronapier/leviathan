//! La clave que da el usuario, y los cifrados con los que se usa. Los algoritmos son de bibliotecas probadas.
//!
//! No se prueba ninguna otra clave ni se busca en ningún sitio. Se borra de la memoria al soltarla y no se puede
//! escribir por descuido: ni `Debug` ni ningún mensaje la muestran.
use aes::cipher::{BlockCipherDecrypt, BlockModeDecrypt, KeyInit, KeyIvInit, StreamCipher, block_padding::Pkcs7};
use base64::{Engine, engine::general_purpose::STANDARD};
use sha2::Digest;
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

/// Clave AES de 256 bits, que se borra al soltarla.
pub type Aes = Zeroizing<[u8; 32]>;
#[derive(Clone)]
pub struct Clave { secreto: Arc<Zeroizing<Vec<u8>>>, openssl: Option<OpenSsl> }
impl std::fmt::Debug for Clave {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Clave(oculta)") }
}
impl Clave {
    /// `None` si está vacía. Se queda con el texto sin copiarlo.
    pub fn nueva(t: String) -> Option<Self> {
        (!t.is_empty()).then(|| Clave { secreto: Arc::new(Zeroizing::new(t.into_bytes())), openssl: None })
    }
    pub fn con_openssl(self, o: Option<OpenSsl>) -> Self { Clave { openssl: o, ..self } }
    pub fn bytes(&self) -> &[u8] { &self.secreto }
    pub fn texto(&self) -> &str { std::str::from_utf8(&self.secreto).unwrap_or_default() }
    /// Una clave AES de 256 bits escrita como la dan los juegos: 64 cifras hexadecimales, con «0x» o sin él; Base64, o
    /// 32 letras tal cual.
    pub fn aes256(&self) -> Option<Aes> {
        let t = self.texto().trim();
        let mut k = Zeroizing::new([0; 32]);
        let h = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")).unwrap_or(t).as_bytes();
        if h.len() == 64 && h.iter().all(u8::is_ascii_hexdigit) {
            let n = |c: u8| (c as char).to_digit(16).unwrap_or(0) as u8;
            for (i, c) in h.chunks(2).enumerate() { k[i] = n(c[0]) << 4 | n(c[1]) }
            return Some(k);
        }
        if t.len() == 44 && let Ok(mut v) = STANDARD.decode(t) {
            let bien = v.len() == 32;
            if bien { k.copy_from_slice(&v) }
            v.zeroize();
            if bien { return Some(k) }
        }
        (t.len() == 32).then(|| { k.copy_from_slice(t.as_bytes()); k })
    }
}

/// Qué pasa con la clave de algo cifrado.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pega {
    Falta,
    /// El formato permite saber que no es esa.
    NoEs,
    /// O no es esa, o está dañado: el formato no permite distinguirlo.
    NoSeSabe,
}
pub const FALTA: &str = "está cifrado: hace falta su clave";
pub const NO_ES: &str = "la clave no es esa";
pub const MAL_ESCRITA: &str = "la clave tiene que ser de AES de 256 bits: 64 cifras hexadecimales, 44 letras en Base64 o 32 letras";
pub const NO_SE_SABE: &str = "la clave no es esa o el archivo está dañado; este cifrado no permite distinguirlo";
/// Lo que se dice cuando algo se descifra sin poder saber si ha salido bien.
pub const DUDOSO: &str = "puede que la clave o las opciones no sean esas";
pub const NO_OPENSSL: &str = "la clave no es esa, se cifró con otras opciones o está dañado; este cifrado no permite distinguirlo";
impl Pega {
    pub fn de(texto: &str) -> Option<Self> {
        [(FALTA, Self::Falta), (NO_ES, Self::NoEs), (MAL_ESCRITA, Self::NoEs), (NO_SE_SABE, Self::NoSeSabe), (NO_OPENSSL, Self::NoSeSabe)].into_iter().find(|x| x.0 == texto).map(|x| x.1)
    }
}

// ---- Cifrados de los juegos ----

/// AES-256 bloque a bloque (ECB). Lo que sobre de 16 bytes se deja como está.
pub fn aes_ecb(clave: &[u8; 32], datos: &mut [u8]) {
    let c = aes::Aes256::new(clave.into());
    let (bloques, _) = datos.as_chunks_mut::<16>();
    for b in bloques { c.decrypt_block(b.into()) }
}
/// AES-256 en modo CFB de 128 bits.
pub fn aes_cfb(clave: &[u8; 32], iv: &[u8; 16], datos: &mut [u8]) {
    use aes::cipher::BlockModeDecrypt;
    let mut c = cfb_mode::Decryptor::<aes::Aes256>::new(clave.into(), iv.into());
    let largo = datos.len();
    let (bloques, resto) = datos.as_chunks_mut::<16>();
    for b in bloques { c.decrypt_block(b.into()) }
    if !largo.is_multiple_of(16) {
        // El último trozo se cifra como si siguiera con ceros.
        let mut u = [0; 16];
        u[..resto.len()].copy_from_slice(resto);
        c.decrypt_block((&mut u).into());
        resto.copy_from_slice(&u[..resto.len()]);
    }
}
/// XXTEA como lo usa Cocos2d-x: la clave se completa con ceros hasta 16 bytes y el último entero dice el largo.
/// `None` si ese largo no encaja: la clave no es esa o los datos están dañados.
pub fn xxtea(clave: &[u8], datos: &[u8]) -> Option<Vec<u8>> {
    let n = datos.len() / 4;
    if n < 2 || !datos.len().is_multiple_of(4) { return None }
    let mut k = Zeroizing::new([0u32; 4]);
    let m = clave.len().min(16);
    bytemuck::cast_slice_mut::<u32, u8>(&mut k[..])[..m].copy_from_slice(&clave[..m]);
    let mut v = vec![0u32; n];
    bytemuck::cast_slice_mut::<u32, u8>(&mut v).copy_from_slice(datos);
    xxtea_nostd::decrypt(bytemuck::cast_slice(&k[..]), bytemuck::cast_slice_mut(&mut v));
    let largo = v.pop()? as usize;
    if largo.div_ceil(4) != n - 1 { return None }
    let b: &[u8] = bytemuck::cast_slice(&v);
    Some(b[..largo].to_vec())
}

// ---- `openssl enc` ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resumen { Md5, Sha1, Sha256, Sha512 }
/// Con qué opciones se cifró con `openssl enc`: la cabecera no lo dice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenSsl { pub bits: u16, pub ctr: bool, pub resumen: Resumen, /// Vueltas de PBKDF2; `None` es la derivación antigua.
    pub vueltas: Option<u32> }
/// Más vueltas no protegen más de un archivo ajeno: solo servirían para tener ocupado el equipo.
pub const VUELTAS: u32 = 10_000_000;
impl std::str::FromStr for OpenSsl {
    type Err = String;
    /// Como en su orden: `aes-256-cbc -pbkdf2 -iter 20000 -md sha512`.
    fn from_str(t: &str) -> Result<Self, String> {
        let mut o = OpenSsl { bits: 256, ctr: false, resumen: Resumen::Sha256, vueltas: None };
        let mut p = t.split_whitespace().map(|x| x.trim_start_matches('-').to_ascii_lowercase());
        while let Some(x) = p.next() {
            match &*x {
                "pbkdf2" => o.vueltas = Some(o.vueltas.unwrap_or(10_000)),
                "iter" => o.vueltas = Some(p.next().and_then(|n| n.parse().ok()).filter(|n| (1..=VUELTAS).contains(n)).ok_or(format!("a «iter» le tiene que seguir un número entre 1 y {VUELTAS}"))?),
                "md" => o.resumen = match p.next().as_deref() {
                    Some("md5") => Resumen::Md5,
                    Some("sha1") => Resumen::Sha1,
                    Some("sha256") => Resumen::Sha256,
                    Some("sha512") => Resumen::Sha512,
                    _ => return Err("a «md» le tiene que seguir md5, sha1, sha256 o sha512".into()),
                },
                "aes128" | "aes192" | "aes256" => o.bits = x[3..].parse().unwrap_or(256),
                _ => {
                    let c: Vec<&str> = x.split('-').collect();
                    match c[..] {
                        ["aes", b @ ("128" | "192" | "256"), m @ ("cbc" | "ctr")] => (o.bits, o.ctr) = (b.parse().unwrap_or(256), m == "ctr"),
                        _ => return Err(format!("no se admite «{}»: se puede poner aes-128, aes-192 o aes-256, seguido de -cbc o -ctr, y las opciones pbkdf2, iter y md", x.chars().take(30).collect::<String>())),
                    }
                }
            }
        }
        Ok(o)
    }
}
impl std::fmt::Display for OpenSsl {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "aes-{}-{}", self.bits, if self.ctr { "ctr" } else { "cbc" })?;
        if let Some(n) = self.vueltas { write!(f, " -pbkdf2 -iter {n}")? }
        write!(f, " -md {}", match self.resumen { Resumen::Md5 => "md5", Resumen::Sha1 => "sha1", Resumen::Sha256 => "sha256", Resumen::Sha512 => "sha512" })
    }
}
/// Los 48 bytes de clave y vector de inicio, como los saca OpenSSL.
fn derivar(clave: &[u8], sal: &[u8], o: OpenSsl) -> Zeroizing<Vec<u8>> {
    let largo = o.bits as usize / 8 + 16;
    let mut k = Zeroizing::new(vec![0; largo]);
    if let Some(n) = o.vueltas {
        match o.resumen {
            Resumen::Md5 => pbkdf2::pbkdf2_hmac::<md5::Md5>(clave, sal, n, &mut k),
            Resumen::Sha1 => pbkdf2::pbkdf2_hmac::<sha1::Sha1>(clave, sal, n, &mut k),
            Resumen::Sha256 => pbkdf2::pbkdf2_hmac::<sha2::Sha256>(clave, sal, n, &mut k),
            Resumen::Sha512 => pbkdf2::pbkdf2_hmac::<sha2::Sha512>(clave, sal, n, &mut k),
        }
        return k;
    }
    // EVP_BytesToKey(3) con una vuelta: cada resumen parte del anterior, la clave y la sal.
    fn cadena<D: Digest>(clave: &[u8], sal: &[u8], k: &mut [u8]) {
        let mut antes = Zeroizing::new(vec![]);
        for t in k.chunks_mut(<D as Digest>::output_size()) {
            let r = D::new().chain_update(&antes[..]).chain_update(clave).chain_update(sal).finalize();
            t.copy_from_slice(&r[..t.len()]);
            *antes = r.to_vec();
        }
    }
    match o.resumen {
        Resumen::Md5 => cadena::<md5::Md5>(clave, sal, &mut k),
        Resumen::Sha1 => cadena::<sha1::Sha1>(clave, sal, &mut k),
        Resumen::Sha256 => cadena::<sha2::Sha256>(clave, sal, &mut k),
        Resumen::Sha512 => cadena::<sha2::Sha512>(clave, sal, &mut k),
    }
    k
}
fn aplicar(datos: &[u8], k: &[u8], o: OpenSsl) -> Option<Vec<u8>> {
    let (c, iv) = k.split_at(k.len() - 16);
    let mut v = datos.to_vec();
    macro_rules! con {
        ($a:ty) => {
            if o.ctr { ctr::Ctr128BE::<$a>::new_from_slices(c, iv).ok()?.apply_keystream(&mut v) }
            else {
                let n = cbc::Decryptor::<$a>::new_from_slices(c, iv).ok()?.decrypt_padded::<Pkcs7>(&mut v).ok()?.len();
                v.truncate(n);
            }
        };
    }
    match o.bits { 128 => con!(aes::Aes128), 192 => con!(aes::Aes192), _ => con!(aes::Aes256) }
    Some(v)
}
/// ¿Tiene pinta de contenido, y no de bytes al azar?
fn plausible(b: &[u8]) -> bool {
    if crate::reconocer(b).is_some() { return true }
    let b = &b[..b.len().min(1 << 16)];
    if std::str::from_utf8(b).map_or_else(|e| e.error_len().is_none() && e.valid_up_to() > 0, |_| true) && !b.contains(&0) { return true }
    let mut n = [0f64; 256];
    b.iter().for_each(|c| n[*c as usize] += 1.0);
    let t = b.len() as f64;
    let e: f64 = n.iter().filter(|x| **x > 0.0).map(|x| x / t).map(|p| -p * p.log2()).sum();
    // Lo que darían tantos bytes al azar, algo menos de 8 cuando son pocos.
    b.len() >= 1024 && e < 7.8 - 255.0 / (2.0 * t * std::f64::consts::LN_2)
}
pub fn es_openssl(b: &[u8]) -> bool { b.starts_with(b"Salted__") || b.starts_with(b"U2FsdGVkX1") }
/// Con la clave del usuario; las opciones, si no las da, son las que pone `openssl enc` solo, ahora y antes.
pub fn abrir_openssl(b: &[u8], s: &mut crate::util::Salida) -> Result<(), String> {
    let texto;
    let b = if b.starts_with(b"Salted__") { b } else {
        let t: Vec<u8> = b.iter().copied().filter(|c| !c.is_ascii_whitespace()).collect();
        texto = STANDARD.decode(t).map_err(|_| "el texto Base64 está cortado o dañado")?;
        &texto
    };
    let (Some(sal), Some(datos)) = (b.get(8..16), b.get(16..).filter(|d| !d.is_empty())) else { return Err("está cortado: no llega a tener datos".into()) };
    let Some(clave) = s.clave.clone() else { return s.intentar("descifrado", Err(FALTA.into())) };
    s.gastar(datos.len())?;
    let opciones: Vec<OpenSsl> = match clave.openssl {
        Some(o) => vec![o],
        None => [(Resumen::Sha256, Some(10_000)), (Resumen::Sha256, None), (Resumen::Md5, None)].into_iter()
            .flat_map(|(resumen, vueltas)| [256, 128, 192].map(|bits| OpenSsl { bits, ctr: false, resumen, vueltas })).collect(),
    };
    if opciones.iter().all(|o| !o.ctr) && datos.len() % 16 != 0 { return Err("está cortado o dañado: su largo no es múltiplo de 16".into()) }
    let mut dudoso = None;
    for o in opciones {
        let Some(v) = aplicar(datos, &derivar(clave.bytes(), sal, o), o) else { continue };
        if plausible(&v) { dudoso = Some((o, v, true)); break }
        if dudoso.is_none() { dudoso = Some((o, v, false)) }
    }
    let Some((o, v, seguro)) = dudoso else { return s.intentar("descifrado", Err(NO_OPENSSL.into())) };
    s.aviso(format!("descifrado con {o}{}{}", if seguro { "" } else { "; este cifrado no lleva comprobación y el resultado no se reconoce: " }, if seguro { "" } else { DUDOSO }));
    s.poner("descifrado", v)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn la_clave_no_se_escribe_y_se_lee_en_sus_formas() {
        let c = Clave::nueva("0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1F".into()).unwrap();
        assert_eq!(format!("{c:?}"), "Clave(oculta)");
        let k: Vec<u8> = (0..32).collect();
        assert_eq!(c.aes256().unwrap()[..], k);
        assert_eq!(Clave::nueva(" AAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh8= ".into()).unwrap().aes256().unwrap()[..], k);
        assert!(Clave::nueva("corta".into()).unwrap().aes256().is_none() && Clave::nueva(String::new()).is_none());
    }
    #[test]
    fn opciones_de_openssl() {
        let o: OpenSsl = "-aes-128-ctr -pbkdf2 -iter 20000 -md sha512".parse().unwrap();
        assert_eq!(o, OpenSsl { bits: 128, ctr: true, resumen: Resumen::Sha512, vueltas: Some(20_000) });
        assert_eq!(o.to_string().parse::<OpenSsl>().unwrap(), o);
        for malo in ["des-ede3-cbc", "-iter 4000000000", "-iter", "-md whirlpool"] { assert!(malo.parse::<OpenSsl>().is_err(), "{malo}") }
    }
    #[test]
    fn xxtea_con_datos_raros() {
        for n in 0..40 { let _ = xxtea(b"clave", &vec![7; n]); }
    }
}
