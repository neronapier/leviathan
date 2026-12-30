//! Formatos que se reconocen por unos bytes fijos: qué son, qué se puede hacer con ellos y de dónde sale cada firma.
//!
//! Aquí no se abre nada. Lo cifrado se describe (con qué, si la cabecera lo dice, y qué hace falta), y de lo que no se
//! reconoce se dice lo que se ve sin inventar una conclusión.
use memchr::memmem;
use rayon::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grupo { Comprimido, Disco, Documento, Datos, Cifrado, Imagen, Audio, Video, Fuente, Juego, Programa }
impl Grupo {
    pub fn nombre(self) -> &'static str {
        match self {
            Self::Comprimido => "Paquete o archivo comprimido",
            Self::Disco => "Imagen de disco o sistema de archivos",
            Self::Documento => "Documento",
            Self::Datos => "Datos de un programa",
            Self::Cifrado => "Datos cifrados o claves",
            Self::Imagen => "Imagen",
            Self::Audio => "Audio",
            Self::Video => "Vídeo",
            Self::Fuente => "Tipo de letra",
            Self::Juego => "Recursos de un juego",
            Self::Programa => "Programa",
        }
    }
}
type Prueba = fn(&[u8]) -> bool;
pub struct Firma {
    pub desde: usize,
    pub bytes: &'static [u8],
    pub nombre: &'static str,
    pub grupo: Grupo,
    /// Qué hace Leviathan con ello, o qué hacer.
    pub que_hacer: &'static str,
    pub fuente: &'static str,
    /// Lo demás que tiene que cumplir. Recibe el archivo desde su principio.
    prueba: Option<Prueba>,
}
impl Firma {
    fn es(&self, b: &[u8]) -> bool { en(b, self.desde, self.bytes) && self.prueba.is_none_or(|p| p(b)) }
    /// ¿Se extrae con lo que ya hay?
    pub fn se_extrae(&self) -> bool { self.que_hacer == ABRE }
    /// ¿Es un paquete de los que todavía no se abren?
    pub fn no_se_extrae(&self) -> bool { self.que_hacer == NO_ABRE }
}
const fn f(desde: usize, bytes: &'static [u8], nombre: &'static str, grupo: Grupo, que_hacer: &'static str, fuente: &'static str) -> Firma {
    Firma { desde, bytes, nombre, grupo, que_hacer, fuente, prueba: None }
}
const fn p(prueba: Prueba, x: Firma) -> Firma { Firma { prueba: Some(prueba), ..x } }

fn en(b: &[u8], i: usize, m: &[u8]) -> bool { b.get(i..i + m.len()) == Some(m) }
fn le16(b: &[u8], i: usize) -> Option<u16> { b.get(i..)?.first_chunk().map(|x| u16::from_le_bytes(*x)) }
fn le32(b: &[u8], i: usize) -> Option<u32> { b.get(i..)?.first_chunk().map(|x| u32::from_le_bytes(*x)) }
fn be16(b: &[u8], i: usize) -> Option<u16> { b.get(i..)?.first_chunk().map(|x| u16::from_be_bytes(*x)) }
fn be32(b: &[u8], i: usize) -> Option<u32> { b.get(i..)?.first_chunk().map(|x| u32::from_be_bytes(*x)) }

const ABRE: &str = "se extrae y se analiza cada programa que contenga";
const RECURSO: &str = "no es código: se describe y, si se puede, se convierte a un formato abierto";
const NO_ABRE: &str = "todavía no se extrae: descomprímelo con su programa y abre lo que salga";
const MONTAR: &str = "todavía no se lee: móntala o extráela con su programa y abre lo que contenga";
const DOCUMENTO: &str = "es un documento, no un programa compilado";
const DATOS: &str = "son datos de un programa, no código compilado";
const MEDIO: &str = "no es código compilado";
const JUEGO: &str = "son recursos de un juego: abre la carpeta entera del juego para sacar lo que se pueda";
const CONSOLA: &str = "es un programa para una consola de juegos, y no se decompila";
const CLAVE: &str = "está cifrado: hace falta su clave o su contraseña, y todavía no se abre con ella";
const CON_CLAVE: &str = "está cifrado: se abre si das su clave";
const AJENO: &str = "está protegido por quien lo hizo: se identifica y no se abre";
const LLAVE: &str = "es una clave o un almacén de claves, no un programa";
const PROGRAMA: &str = "es un programa";

const FILE: &str = "file(1) 5.48";
const JUEGOS: &str = "lector propio, en crates/lev-juegos";

use Grupo::*;
#[rustfmt::skip]
pub static FIRMAS: &[Firma] = &[
    // Cifrados y claves.
    f(0, b"Salted__", "Cifrado con OpenSSL (enc)", Cifrado, CON_CLAVE, "openssl-enc(1), apps/enc.c"),
    f(0, b"U2FsdGVkX1", "Cifrado con OpenSSL (enc), en Base64", Cifrado, CON_CLAVE, "openssl-enc(1), opción -a"),
    f(0, b"age-encryption.org/v", "Cifrado con age", Cifrado, CLAVE, "age-encryption.org/v1"),
    f(0, b"-----BEGIN AGE ENCRYPTED FILE-----", "Cifrado con age, en texto", Cifrado, CLAVE, "age-encryption.org/v1"),
    f(0, b"-----BEGIN PGP MESSAGE-----", "Mensaje de PGP, en texto", Cifrado, CLAVE, "RFC 9580, 6.2"),
    f(0, b"-----BEGIN PGP PUBLIC KEY BLOCK-----", "Clave pública de PGP", Cifrado, LLAVE, "RFC 9580, 6.2"),
    f(0, b"-----BEGIN PGP PRIVATE KEY BLOCK-----", "Clave privada de PGP", Cifrado, LLAVE, "RFC 9580, 6.2"),
    f(0, b"-----BEGIN PGP SIGNATURE-----", "Firma de PGP", Cifrado, LLAVE, "RFC 9580, 6.2"),
    f(0, b"LUKS\xba\xbe", "Disco cifrado con LUKS", Cifrado, CLAVE, "LUKS1 On-Disk Format 1.2.3; LUKS2 On-Disk Format 1.1"),
    f(3, b"-FVE-FS-", "Disco cifrado con BitLocker", Cifrado, CLAVE, "libbde, BitLocker Drive Encryption (BDE) format"),
    f(0, b"\x03\xd9\xa2\x9a\x67\xfb\x4b\xb5", "Base de contraseñas de KeePass 2", Cifrado, CLAVE, "keepass.info, KDBX 4"),
    f(0, b"\x03\xd9\xa2\x9a\x65\xfb\x4b\xb5", "Base de contraseñas de KeePass 1", Cifrado, CLAVE, FILE),
    f(0, b"PWS3", "Base de contraseñas de Password Safe", Cifrado, CLAVE, "Password Safe, formatV3.txt"),
    f(0, b"$ANSIBLE_VAULT;", "Cifrado con Ansible Vault", Cifrado, CLAVE, "Ansible, Vault payload format 1.1"),
    p(|b| b.get(3).is_some_and(|v| (1..=3).contains(v)) && b.get(4) == Some(&0), f(0, b"AES", "Cifrado con AES Crypt", Cifrado, CLAVE, "aescrypt.com, AES Crypt File Format")),
    f(0, b"-----BEGIN ENCRYPTED PRIVATE KEY-----", "Clave privada cifrada", Cifrado, LLAVE, "RFC 7468, 11"),
    f(0, b"-----BEGIN OPENSSH PRIVATE KEY-----", "Clave privada de OpenSSH", Cifrado, LLAVE, "OpenSSH, PROTOCOL.key"),
    f(8, b"KBXf", "Llavero de GnuPG", Cifrado, LLAVE, FILE),
    f(0, b"\xce\xce\xce\xce\x00\x00\x00\x02", "Almacén de claves de Java (JCEKS)", Cifrado, LLAVE, FILE),
    f(0, b"\xfe\xed\xfe\xed\x00\x00\x00\x02", "Almacén de claves de Java (JKS)", Cifrado, LLAVE, FILE),
    f(0, b"CCZp", "Textura CCZ cifrada de Cocos2d-x", Cifrado, AJENO, JUEGOS),
    f(0, b"RPGMV\0\0\0", "Recurso cifrado de RPG Maker MV o MZ", Cifrado, AJENO, JUEGOS),
    f(0, b"RGSSAD\0", "Archivo cifrado de RPG Maker (RGSSAD)", Cifrado, AJENO, JUEGOS),

    // Comprimidos y paquetes.
    p(|b| b.get(2) == Some(&8) && b.get(3).is_some_and(|x| x & 0xe0 == 0), f(0, b"\x1f\x8b", "GZIP", Comprimido, ABRE, "RFC 1952")),
    p(|b| b.get(3).is_some_and(|x| (b'1'..=b'9').contains(x)) && (en(b, 4, b"1AY&SY") || en(b, 4, b"\x17rE8P\x90")), f(0, b"BZh", "BZIP2", Comprimido, ABRE, FILE)),
    f(0, b"\xfd7zXZ\0", "XZ", Comprimido, ABRE, "The .xz File Format 1.2.1"),
    f(0, b"\x28\xb5\x2f\xfd", "Zstandard", Comprimido, ABRE, "RFC 8878"),
    f(0, b"7z\xbc\xaf\x27\x1c", "7-Zip", Comprimido, ABRE, "7-Zip, 7zFormat.txt"),
    f(0, b"PK\x03\x04", "ZIP (MSIX u otro)", Comprimido, ABRE, "PKWARE APPNOTE 6.3.10, 4.3.7"),
    f(0, b"!<arch>\ndebian", "Paquete DEB", Comprimido, ABRE, "deb(5)"),
    f(0, b"!<arch>\n", "Biblioteca estática (ar)", Comprimido, ABRE, "ar(5)"),
    f(0, b"\xed\xab\xee\xdb", "Paquete RPM", Comprimido, ABRE, FILE),
    f(0, b"xar!", "Paquete PKG (macOS)", Comprimido, NO_ABRE, FILE),
    p(|b| le32(b, 4) == Some(0), f(0, b"MSCF", "Cabinet", Comprimido, ABRE, "MS-CAB, 2.1")),
    f(257, b"ustar", "TAR", Comprimido, ABRE, "POSIX.1-2017, pax"),
    f(0, b"Rar!\x1a\x07\x00", "RAR", Comprimido, NO_ABRE, FILE),
    f(0, b"Rar!\x1a\x07\x01\x00", "RAR 5", Comprimido, NO_ABRE, "rarlab.com, RAR 5.0 archive format"),
    f(0, b"\x04\x22\x4d\x18", "LZ4", Comprimido, NO_ABRE, "LZ4 Frame Format 1.6.4"),
    f(0, b"\x02\x21\x4c\x18", "LZ4 antiguo", Comprimido, NO_ABRE, "LZ4 Frame Format 1.6.4, Legacy frame"),
    p(|b| b.get(4) == Some(&1), f(0, b"LZIP", "LZIP", Comprimido, NO_ABRE, FILE)),
    f(0, b"\x89LZO\0\r\n\x1a\n", "LZOP", Comprimido, NO_ABRE, FILE),
    p(|b| b.get(2).is_some_and(|x| x & 0x60 == 0 && (9..=16).contains(&(x & 0x1f))), f(0, b"\x1f\x9d", "compress (.Z)", Comprimido, NO_ABRE, FILE)),
    f(0, b"\xff\x06\x00\x00sNaPpY", "Snappy", Comprimido, NO_ABRE, "Snappy framing format"),
    f(7, b"**ACE**", "ACE", Comprimido, NO_ABRE, FILE),
    p(|b| le16(b, 2).is_some_and(|n| (30..=2600).contains(&n)) && b.get(10) == Some(&2), f(0, b"\x60\xea", "ARJ", Comprimido, NO_ABRE, FILE)),
    p(|b| b.get(5).is_some_and(|c| b"01234567dsx".contains(c)) && b.get(6) == Some(&b'-'), f(2, b"-lh", "LHA", Comprimido, NO_ABRE, FILE)),
    f(0, b"StuffIt (c)1997-", "StuffIt", Comprimido, NO_ABRE, FILE),
    f(0, b"MSWIM\0\0\0", "Imagen de Windows (WIM)", Comprimido, NO_ABRE, FILE),
    f(0, b"\xef\xbe\xad\xdeNullsoftInst", "Datos de un instalador de NSIS", Comprimido, NO_ABRE, "NSIS, fileform.h (FH_SIG)"),
    f(0, b"Inno Setup Setup Data (", "Datos de un instalador de Inno Setup", Comprimido, NO_ABRE, "Inno Setup, Shared.Struct.pas (SetupID)"),
    f(0, b"~Module signature appended~\n", "Firma de un módulo de Linux", Programa, PROGRAMA, "Linux, include/linux/module_signature.h"),
    p(|b| en(b, 512, b"MPQ\x1a") || en(b, 512, b"MPQ\x1b"), f(0, b"HM3W", "Mapa de Warcraft III", Juego, ABRE, "StormLib, SFileOpenArchive.cpp")),
    p(|b| le32(b, 4).is_some_and(|n| (32..=1024).contains(&n)), f(0, b"MPQ\x1a", "MPQ", Juego, ABRE, "StormLib, StormLib.h (ID_MPQ)")),
    f(0, b"MPQ\x1b", "MPQ", Juego, ABRE, "StormLib, StormLib.h (ID_MPQ_USERDATA)"),
    f(0, b"070701", "CPIO", Comprimido, ABRE, "cpio(5), New ASCII"),
    f(0, b"070702", "CPIO", Comprimido, ABRE, "cpio(5), New CRC"),

    // Discos y sistemas de archivos.
    f(32769, b"CD001", "ISO 9660", Disco, ABRE, "ECMA-119, 8.1"),
    f(0, b"QFI\xfb", "Disco de QEMU (QCOW)", Disco, MONTAR, "QEMU, docs/interop/qcow2"),
    f(0, b"KDMV", "Disco de VMware (VMDK)", Disco, MONTAR, FILE),
    f(0, b"# Disk DescriptorFile", "Descripción de un disco de VMware (VMDK)", Disco, MONTAR, "libvmdk, VMware Virtual Disk Format"),
    f(64, b"\x7f\x10\xda\xbe", "Disco de VirtualBox (VDI)", Disco, MONTAR, FILE),
    f(0, b"conectix", "Disco de Hyper-V (VHD)", Disco, MONTAR, "Microsoft, Virtual Hard Disk Image Format"),
    f(0, b"vhdxfile", "Disco de Hyper-V (VHDX)", Disco, MONTAR, "MS-VHDX, 2.2.1"),
    f(0, b"EVF\x09\x0d\x0a\xff\x00", "Copia forense de un disco (EWF)", Disco, MONTAR, FILE),
    f(0, b"hsqs", "SquashFS", Disco, ABRE, "Linux, fs/squashfs/squashfs_fs.h"),
    f(3, b"NTFS    ", "Volumen NTFS", Disco, MONTAR, FILE),
    f(3, b"EXFAT   ", "Volumen exFAT", Disco, MONTAR, "Microsoft, exFAT file system specification, 3.1"),
    f(82, b"FAT32   ", "Volumen FAT32", Disco, MONTAR, "Microsoft, FAT32 File System Specification"),
    f(54, b"FAT16   ", "Volumen FAT16", Disco, MONTAR, "Microsoft, FAT32 File System Specification"),
    f(54, b"FAT12   ", "Volumen FAT12", Disco, MONTAR, "Microsoft, FAT32 File System Specification"),
    f(512, b"EFI PART", "Disco con particiones GPT", Disco, MONTAR, "UEFI 2.10, 5.3.2"),
    f(65600, b"_BHRfS_M", "Volumen Btrfs", Disco, MONTAR, FILE),
    p(|b| be32(b, 4).is_some_and(|n| n.is_power_of_two() && (512..=65536).contains(&n)), f(0, b"XFSB", "Volumen XFS", Disco, MONTAR, FILE)),
    p(|b| le16(b, 1082).is_some_and(|x| x <= 7) && le32(b, 1048).is_some_and(|x| x <= 6) && le32(b, 1100).is_some_and(|x| x <= 1), f(1080, b"\x53\xef", "Volumen ext2, ext3 o ext4", Disco, MONTAR, "Linux, fs/ext4/ext4.h")),
    f(0, b"ANDROID!", "Imagen de arranque de Android", Disco, MONTAR, FILE),
    f(0, b"\x3a\xff\x26\xed\x01\x00", "Imagen dispersa de Android", Disco, MONTAR, FILE),
    f(0, b"\x27\x05\x19\x56", "Imagen de U-Boot", Disco, MONTAR, FILE),

    // Documentos.
    f(0, b"%PDF-", "PDF", Documento, DOCUMENTO, "ISO 32000-1, 7.5.2"),
    f(0, b"\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1", "OLE compuesto (MSI u otro)", Comprimido, ABRE, "MS-CFB, 2.2"),
    f(0, b"{\\rtf", "RTF", Documento, DOCUMENTO, FILE),
    f(0, b"%!PS", "PostScript", Documento, DOCUMENTO, FILE),
    f(0, b"AT&TFORM", "DjVu", Documento, DOCUMENTO, FILE),
    f(0, b"ITSF\x03\0\0\0", "Ayuda de Windows (CHM)", Documento, DOCUMENTO, FILE),
    f(60, b"BOOKMOBI", "Libro Mobipocket o Kindle", Documento, DOCUMENTO, FILE),

    // Bases de datos y datos de programas.
    f(0, b"SQLite format 3\0", "SQLite", Datos, RECURSO, "sqlite.org/fileformat, 1.3"),
    f(0, b"\0\x01\0\0Standard Jet DB", "Base de datos de Access", Datos, DATOS, FILE),
    f(0, b"\0\x01\0\0Standard ACE DB", "Base de datos de Access", Datos, DATOS, FILE),
    f(0, b"\x89HDF\r\n\x1a\n", "HDF5", Datos, DATOS, "HDF5 File Format 3.0, II.A"),
    p(|b| b.ends_with(b"PAR1"), f(0, b"PAR1", "Apache Parquet", Datos, DATOS, "Apache Parquet, File format")),
    f(0, b"Obj\x01", "Apache Avro", Datos, DATOS, "Apache Avro, Object container files"),
    p(|b| b.get(5..9).is_some_and(|x| x.iter().all(u8::is_ascii_digit)), f(0, b"REDIS", "Copia de Redis (RDB)", Datos, DATOS, FILE)),
    f(0, b"\xd4\xc3\xb2\xa1\x02\x00\x04\x00", "Captura de red (pcap)", Datos, DATOS, "pcap-savefile(5)"),
    f(0, b"\xa1\xb2\xc3\xd4\x00\x02\x00\x04", "Captura de red (pcap)", Datos, DATOS, "pcap-savefile(5)"),
    p(|b| en(b, 8, b"\x4d\x3c\x2b\x1a") || en(b, 8, b"\x1a\x2b\x3c\x4d"), f(0, b"\x0a\x0d\x0d\x0a", "Captura de red (pcapng)", Datos, DATOS, "IETF, draft-ietf-opsawg-pcapng, 4.1")),
    f(0, b"ElfFile\0", "Registro de sucesos de Windows (EVTX)", Datos, DATOS, FILE),
    p(|b| le32(b, 20) == Some(1), f(0, b"regf", "Registro de Windows", Datos, DATOS, FILE)),
    f(0, b"!BDN", "Correo de Outlook (PST)", Datos, DATOS, "MS-PST, 2.2.2.6"),
    f(0, b"MDMP\x93\xa7", "Volcado de memoria de Windows (minidump)", Datos, DATOS, FILE),
    p(|b| le32(b, 4).is_some_and(|v| v & 0xffff <= 1), f(0, b"\xde\x12\x04\x95", "Traducciones de gettext", Datos, DATOS, "GNU gettext, 10.3")),
    f(0, b"\x93NUMPY", "Matriz de NumPy", Datos, DATOS, "NumPy, numpy.lib.format"),
    p(|b| le32(b, 4).is_some_and(|v| (1..=3).contains(&v)), f(0, b"GGUF", "Modelo de IA (GGUF)", Datos, DATOS, "ggml, docs/gguf.md")),

    // Imágenes.
    f(0, b"\x89PNG\r\n\x1a\n", "PNG", Imagen, RECURSO, "W3C, PNG, 5.2"),
    p(|b| b.get(3).is_some_and(|x| (0xc0..=0xfe).contains(x)) && be16(b, 4).is_some_and(|n| n >= 2 && b.get(4 + n as usize) == Some(&0xff)), f(0, b"\xff\xd8\xff", "JPEG", Imagen, RECURSO, "ITU-T T.81, B.1")),
    f(0, b"GIF87a", "GIF", Imagen, RECURSO, "CompuServe, GIF87a"),
    f(0, b"GIF89a", "GIF", Imagen, RECURSO, "CompuServe, GIF89a"),
    p(|b| en(b, 6, &[0; 4]) && le32(b, 14).is_some_and(|x| [12, 40, 52, 56, 64, 108, 124].contains(&x)), f(0, b"BM", "BMP", Imagen, RECURSO, "Microsoft, BITMAPFILEHEADER")),
    f(0, b"II*\0", "TIFF", Imagen, MEDIO, "Adobe, TIFF 6.0, 2"),
    f(0, b"MM\0*", "TIFF", Imagen, MEDIO, "Adobe, TIFF 6.0, 2"),
    p(|b| en(b, 8, b"WEBP"), f(0, b"RIFF", "WebP", Imagen, RECURSO, "RFC 9649, 2.4")),
    p(|b| be16(b, 4) == Some(1), f(0, b"8BPS", "Photoshop (PSD)", Imagen, MEDIO, "Adobe Photoshop File Formats")),
    f(0, b"\0\0\0\x0cJXL \r\n\x87\n", "JPEG XL", Imagen, MEDIO, FILE),
    f(0, b"\0\0\0\x0cjP  \r\n\x87\n", "JPEG 2000", Imagen, MEDIO, FILE),
    p(|b| ["avif", "heic", "heix", "mif1"].iter().any(|m| en(b, 8, m.as_bytes())), f(4, b"ftyp", "AVIF o HEIC", Imagen, MEDIO, FILE)),
    f(0, b"\x76\x2f\x31\x01", "OpenEXR", Imagen, MEDIO, FILE),
    f(0, b"#?RADIANCE", "Radiance HDR", Imagen, MEDIO, FILE),
    p(|b| le32(b, 4) == Some(124), f(0, b"DDS ", "DDS", Imagen, RECURSO, "Microsoft, DDS_HEADER")),
    f(0, b"\xabKTX 11\xbb\r\n\x1a\n", "KTX", Imagen, RECURSO, "Khronos, KTX 1.0"),
    f(0, b"\xabKTX 20\xbb\r\n\x1a\n", "KTX 2", Imagen, RECURSO, "Khronos, KTX 2.0"),
    p(|b| b.get(12).is_some_and(|c| (3..=4).contains(c)), f(0, b"qoif", "QOI", Imagen, MEDIO, "qoiformat.org, QOI 1.0")),
    f(0, b"gimp xcf ", "GIMP (XCF)", Imagen, MEDIO, FILE),
    p(|b| be32(b, 4).is_some_and(|n| n >= 16), f(0, b"icns", "Iconos de macOS", Imagen, MEDIO, FILE)),
    f(0, b"\xd7\xcd\xc6\x9a\0\0", "WMF", Imagen, MEDIO, "MS-WMF, 2.3.2.3"),

    // Audio y vídeo.
    p(|b| en(b, 8, b"WAVE"), f(0, b"RIFF", "WAV", Audio, RECURSO, "Microsoft, RIFF")),
    p(|b| en(b, 8, b"AVI "), f(0, b"RIFF", "AVI", Video, MEDIO, "Microsoft, RIFF")),
    p(|b| en(b, 8, b"AIFF") || en(b, 8, b"AIFC"), f(0, b"FORM", "AIFF", Audio, MEDIO, FILE)),
    f(0, b"fLaC", "FLAC", Audio, RECURSO, "RFC 9639, 6"),
    p(|b| b.get(4) == Some(&0), f(0, b"OggS", "Ogg", Audio, RECURSO, "RFC 3533, 6")),
    p(|b| b.get(3).is_some_and(|v| (2..=4).contains(v)) && b.get(6..10).is_some_and(|x| x.iter().all(|c| *c < 128)), f(0, b"ID3", "MP3", Audio, RECURSO, "id3.org, ID3v2.3.0, 3.1")),
    p(|b| be32(b, 4) == Some(6), f(0, b"MThd", "MIDI", Audio, MEDIO, FILE)),
    p(|b| ["M4A ", "M4B "].iter().any(|m| en(b, 8, m.as_bytes())), f(4, b"ftyp", "M4A", Audio, MEDIO, FILE)),
    f(0, b"wvpk", "WavPack", Audio, MEDIO, FILE),
    f(0, b"#!AMR", "AMR", Audio, MEDIO, "RFC 4867, 5.1"),
    f(0, b"Extended Module: ", "Música XM", Audio, MEDIO, FILE),
    p(|b| b.get(8..12).is_some_and(|x| x.iter().all(|c| c.is_ascii_graphic() || *c == b' ')), f(4, b"ftyp", "MP4 o similar", Video, MEDIO, "ISO/IEC 14496-12, 4.3")),
    f(0, b"\x1a\x45\xdf\xa3", "Matroska o WebM", Video, MEDIO, "RFC 8794, 11.2.1"),
    p(|b| b.get(4).is_some_and(|x| x & 0xfa == 0), f(0, b"FLV\x01", "FLV", Video, MEDIO, FILE)),
    f(0, b"\x30\x26\xb2\x75\x8e\x66\xcf\x11\xa6\xd9\x00\xaa\x00\x62\xce\x6c", "Windows Media (ASF)", Video, MEDIO, "Microsoft, ASF, 10.1"),
    p(|b| b.get(3).is_some_and(|c| b"bdfghik".contains(c)), f(0, b"BIK", "Bink", Video, MEDIO, FILE)),

    // Tipos de letra.
    p(|b| be16(b, 4).is_some_and(|n| (4..=64).contains(&n)) && b.get(12..16).is_some_and(|x| x.iter().all(|c| c.is_ascii_graphic() || *c == b' ')), f(0, b"\0\x01\0\0", "TrueType", Fuente, RECURSO, "OpenType 1.9, Table directory")),
    p(|b| be16(b, 4).is_some_and(|n| (4..=64).contains(&n)), f(0, b"OTTO", "OpenType", Fuente, RECURSO, "OpenType 1.9, Table directory")),
    p(|b| en(b, 4, b"\0\x01\0\0") || en(b, 4, b"\0\x02\0\0"), f(0, b"ttcf", "Colección de tipos de letra", Fuente, RECURSO, "OpenType 1.9, Font collections")),
    f(0, b"wOFF", "WOFF", Fuente, RECURSO, "W3C, WOFF 1.0, 4"),
    f(0, b"wOF2", "WOFF2", Fuente, RECURSO, "W3C, WOFF 2.0, 4.1"),

    // Juegos.
    f(0, b"UnityFS\0", "Paquete de recursos de Unity", Juego, JUEGO, JUEGOS),
    f(0, b"UnityWeb\0", "Paquete de recursos de Unity", Juego, JUEGO, JUEGOS),
    f(0, b"UnityRaw\0", "Paquete de recursos de Unity", Juego, JUEGO, JUEGOS),
    f(0, b"GDPC", "Paquete de Godot", Juego, JUEGO, JUEGOS),
    f(0, b"\xc1\x83\x2a\x9e", "Recurso de Unreal Engine", Juego, JUEGO, JUEGOS),
    f(0, b"-==--==--==--==-", "Índice de contenedor de Unreal (.utoc)", Juego, JUEGO, JUEGOS),
    f(0, b"RPA-3.0 ", "Archivo de Ren'Py", Juego, JUEGO, JUEGOS),
    f(0, b"RPA-2.0 ", "Archivo de Ren'Py", Juego, JUEGO, JUEGOS),
    p(|b| en(b, 8, b"GEN8"), f(0, b"FORM", "Datos de GameMaker", Juego, JUEGO, JUEGOS)),
    f(0, b"\x34\x12\xaa\x55", "Paquete de Source (VPK)", Juego, JUEGO, JUEGOS),
    f(0, b"VBSP", "Mapa de Source (BSP)", Juego, JUEGO, JUEGOS),
    p(|b| le32(b, 8).is_some_and(|x| (x as usize) <= b.len()), f(0, b"IWAD", "Datos de Doom (WAD)", Juego, JUEGO, FILE)),
    p(|b| le32(b, 8).is_some_and(|x| (x as usize) <= b.len()), f(0, b"PWAD", "Datos de Doom (WAD)", Juego, JUEGO, FILE)),
    p(|b| le32(b, 4).is_some_and(|v| v <= 1), f(0, b"FSB5", "Sonidos de FMOD", Juego, JUEGO, "vgmstream, src/meta/fsb5.c")),
    f(0, b"NES\x1a", "Juego de NES", Juego, CONSOLA, FILE),
    f(0, b"\x80\x37\x12\x40", "Juego de Nintendo 64", Juego, CONSOLA, FILE),
    f(0x104, b"\xce\xed\x66\x66\xcc\x0d\x00\x0b", "Juego de Game Boy", Juego, CONSOLA, FILE),
    f(4, b"\x24\xff\xae\x51\x69\x9a\xa2\x21", "Juego de Game Boy Advance", Juego, CONSOLA, FILE),

    // Programas: aquí solo para encontrarlos dentro de otros datos.
    p(|b| b.get(4).is_some_and(|x| [1, 2].contains(x)) && b.get(5).is_some_and(|x| [1, 2].contains(x)) && b.get(6) == Some(&1), f(0, b"\x7fELF", "ELF", Programa, PROGRAMA, "System V ABI, 4")),
    p(|b| le32(b, 0x3c).is_some_and(|x| (0x40..0x1000).contains(&x) && en(b, x as usize, b"PE\0\0")), f(0, b"MZ", "PE", Programa, PROGRAMA, "Microsoft, PE Format")),
    f(0, b"\0asm\x01\0\0\0", "WebAssembly", Programa, PROGRAMA, "W3C, WebAssembly, 5.5.16"),
    p(|b| b.get(4..7).is_some_and(|x| x.iter().all(u8::is_ascii_digit)) && b.get(7) == Some(&0), f(0, b"dex\n", "DEX (Android)", Programa, PROGRAMA, "Android, Dalvik executable format")),
];

/// Qué es, por su principio. La primera que encaja.
pub fn de(b: &[u8]) -> Option<&'static Firma> { FIRMAS.iter().find(|f| f.es(b)) }

/// Hasta dónde se busca por dentro: es una pista, y no puede costar minutos.
const POR_DENTRO: usize = 64 << 20;
/// Firmas conocidas dentro de un trozo, sin contar la de su principio, con su posición en él. Solo las que no salen por
/// azar: seis bytes, o cuatro y otra comprobación.
pub fn dentro(b: &[u8], tope: usize) -> Vec<(usize, &'static Firma)> {
    let b = &b[..b.len().min(POR_DENTRO)];
    let mut v: Vec<(usize, &Firma)> = FIRMAS.par_iter().filter(|f| f.bytes.len() >= 6 || f.bytes.len() >= 4 && f.prueba.is_some()).flat_map_iter(|f| {
        memmem::find_iter(b, f.bytes).filter_map(move |i| i.checked_sub(f.desde)).filter(move |i| *i > 0 && f.es(&b[*i..])).take(tope).map(move |i| (i, f))
    }).collect();
    v.sort_by_key(|x| x.0);
    v.dedup_by_key(|x| x.0);
    v.truncate(tope);
    v
}

// ---- Lo cifrado ----

/// Con qué está cifrado, si se sabe, y qué hace falta para abrirlo.
#[derive(Clone, Debug, PartialEq)]
pub struct Cifra { pub con: String, pub falta: String }
fn cifra(con: impl Into<String>, falta: impl Into<String>) -> Option<Cifra> { Some(Cifra { con: con.into(), falta: falta.into() }) }
const CONTRASENA: &str = "la contraseña";

fn texto(b: &[u8]) -> String { b.iter().take_while(|c| c.is_ascii_graphic()).map(|c| *c as char).collect() }
/// El valor que sigue a `clave` en un JSON o un XML, sin interpretarlo entero.
fn valor(b: &[u8], clave: &str) -> Option<String> {
    let i = memmem::find(b, clave.as_bytes())? + clave.len();
    let r = b.get(i..(i + 80).min(b.len()))?;
    let r = r.iter().position(|c| *c == b'"').map(|k| &r[k + 1..])?;
    Some(r.iter().take_while(|c| **c != b'"').map(|c| *c as char).filter(|c| c.is_ascii_graphic()).collect())
}
pub fn cifrado(b: &[u8]) -> Option<Cifra> {
    let desde = |i: usize, n: usize| b.get(i..i + n).unwrap_or_default();
    if b.starts_with(b"Salted__") || b.starts_with(b"U2FsdGVkX1") { return cifra("la cabecera no dice con qué: solo trae la sal", "la contraseña, y saber con qué cifrado y qué derivación de clave se hizo (las opciones que se dieron a «openssl enc»)") }
    if b.starts_with(b"LUKS\xba\xbe") {
        if be16(b, 6) == Some(1) { return cifra(format!("LUKS 1: {}-{}, clave de {} bits, con {}", texto(desde(8, 32)), texto(desde(40, 32)), be32(b, 108)?.checked_mul(8)?, texto(desde(72, 32))), "la contraseña o el archivo de clave") }
        let j = &b[..b.len().min(1 << 20)];
        let con = valor(j, "\"encryption\":").map_or("el cifrado no se lee en la cabecera".into(), |c| c);
        return cifra(format!("LUKS {}: {con}", be16(b, 6)?), "la contraseña o el archivo de clave");
    }
    if en(b, 3, b"-FVE-FS-") { return cifra("BitLocker (AES); la variante está más adentro y no se mira", "la contraseña, la clave de recuperación de 48 cifras o el chip del equipo") }
    if b.starts_with(b"\x03\xd9\xa2\x9a") { return keepass(b) }
    if b.starts_with(b"PWS3") { return cifra("Twofish de 256 bits", CONTRASENA) }
    if b.starts_with(b"age-encryption.org/v") { return age(b) }
    if b.starts_with(b"-----BEGIN AGE ENCRYPTED") { return cifra("ChaCha20-Poly1305", "la contraseña o la clave privada de quien tenía que recibirlo") }
    if let Some(r) = b.strip_prefix(b"$ANSIBLE_VAULT;") { return cifra(texto(&r[..r.len().min(60)]).split(';').nth(1).unwrap_or("AES256").to_string(), "la contraseña del almacén") }
    if en(b, 0, b"AES") && b.get(4) == Some(&0) && b.get(3).is_some_and(|v| (1..=3).contains(v)) { return cifra("AES de 256 bits, en modo CBC", CONTRASENA) }
    if b.starts_with(b"-----BEGIN PGP MESSAGE-----") { return armadura(b).and_then(|v| pgp(&v)) }
    if b.starts_with(b"-----BEGIN OPENSSH PRIVATE KEY-----") {
        let v = armadura(b)?;
        let r = v.strip_prefix(b"openssh-key-v1\0")?;
        let c = texto(r.get(4..4 + (be32(r, 0)? as usize).min(40))?);
        return if c == "none" { None } else { cifra(c, "la contraseña de la clave") };
    }
    if b.starts_with(b"-----BEGIN ") && let Some(i) = memmem::find(&b[..b.len().min(400)], b"DEK-Info: ") { return cifra(texto(&b[i + 10..]).split(',').next().unwrap_or_default().to_string(), "la contraseña de la clave") }
    if b.starts_with(b"-----BEGIN ENCRYPTED PRIVATE KEY-----") { return cifra("PKCS #8; el cifrado va dentro y no se mira", "la contraseña de la clave") }
    if b.starts_with(b"%PDF-") { return pdf(b) }
    if b.starts_with(b"\xd0\xcf\x11\xe0") {
        let n: Vec<u8> = "EncryptedPackage".encode_utf16().flat_map(u16::to_le_bytes).collect();
        memmem::find(b, &n)?;
        return cifra(match (valor(b, "cipherAlgorithm="), valor(b, "keyBits=")) { (Some(c), Some(k)) => format!("documento de Office con {c} de {k} bits"), _ => "documento de Office; la cabecera no dice con qué de forma legible".into() }, CONTRASENA);
    }
    if b.starts_with(b"PK") { return zip(b) }
    if b.starts_with(b"7z\xbc\xaf\x27\x1c") {
        let (i, n) = (le32(b, 12)? as usize + 32, le32(b, 20)? as usize);
        // El identificador de su cifrado, en el índice; sale también cuando el propio índice va cifrado.
        memmem::find(b.get(i..i.checked_add(n)?)?, b"\x06\xf1\x07\x01")?;
        return cifra("AES de 256 bits, en modo CBC, con SHA-256", CONTRASENA);
    }
    if b.starts_with(b"Rar!\x1a\x07\x01\x00") { return if b.get(12).is_some_and(|x| x & 0x80 == 0) && b.get(13) == Some(&4) { cifra("AES de 256 bits, también la lista de archivos", CONTRASENA) } else { None } }
    if b.starts_with(b"Rar!\x1a\x07\x00") { return if le16(b, 10)? & 0x80 != 0 { cifra("AES de 128 bits, también la lista de archivos", CONTRASENA) } else { None } }
    pgp(b)
}
fn keepass(b: &[u8]) -> Option<Cifra> {
    const FALTA: &str = "la contraseña maestra y, si lo lleva, su archivo de clave";
    if b.get(4) == Some(&0x65) { return cifra(if le32(b, 8)? & 8 != 0 { "Twofish de 256 bits" } else { "AES de 256 bits" }, FALTA) }
    let (mayor, mut i) = (le16(b, 10)?, 12);
    for _ in 0..32 {
        let id = *b.get(i)?;
        let (n, k) = if mayor >= 4 { (le32(b, i + 1)? as usize, i + 5) } else { (le16(b, i + 1)? as usize, i + 3) };
        let v = b.get(k..k.checked_add(n)?)?;
        if id == 2 {
            let con = match v.first() { Some(0x31) => "AES de 256 bits", Some(0xd6) => "ChaCha20", Some(0xad) => "Twofish de 256 bits", _ => "un cifrado que no se reconoce" };
            return cifra(con, FALTA);
        }
        if id == 0 { break }
        i = k + n;
    }
    cifra("la cabecera no dice con qué", FALTA)
}
fn age(b: &[u8]) -> Option<Cifra> {
    let t = String::from_utf8_lossy(&b[..b.len().min(8192)]);
    let para: Vec<&str> = t.lines().skip(1).take_while(|l| !l.starts_with("---")).filter_map(|l| l.strip_prefix("-> ")?.split(' ').next()).collect();
    let falta = if para.contains(&"scrypt") { CONTRASENA.to_string() } else { format!("la clave privada de quien tenía que recibirlo ({})", if para.is_empty() { "no se lee para quién".into() } else { para.iter().take(5).copied().collect::<Vec<_>>().join(", ") }) };
    cifra("ChaCha20-Poly1305", falta)
}
/// El contenido binario de un bloque con guiones y Base64.
fn armadura(b: &[u8]) -> Option<Vec<u8>> {
    let t = String::from_utf8_lossy(&b[..b.len().min(1 << 16)]);
    let (mut v, mut bits, mut n) = (vec![], 0u32, 0);
    // En PGP puede haber líneas «Clave: valor» antes de una vacía.
    for l in t.lines().skip(1).filter(|l| !l.contains(':')).take_while(|l| !l.starts_with("-----") && !l.starts_with('=')) {
        for c in l.trim().bytes().take_while(|c| *c != b'=') {
            let x = match c { b'A'..=b'Z' => c - b'A', b'a'..=b'z' => c - b'a' + 26, b'0'..=b'9' => c - b'0' + 52, b'+' => 62, b'/' => 63, _ => return None };
            (bits, n) = (bits << 6 | x as u32, n + 6);
            if n >= 8 { n -= 8; v.push((bits >> n) as u8); bits &= (1 << n) - 1; }
        }
    }
    Some(v)
}
/// Etiqueta de un paquete de PGP, dónde empieza lo que lleva y dónde el siguiente, si se sabe.
fn paquete_pgp(b: &[u8], i: usize) -> Option<(u8, usize, Option<usize>)> {
    let c = *b.get(i)?;
    if c & 0x80 == 0 { return None }
    if c & 0x40 != 0 {
        let (ini, n) = match *b.get(i + 1)? {
            x @ 0..192 => (i + 2, Some(x as usize)),
            x @ 192..224 => (i + 3, Some((x as usize - 192) * 256 + *b.get(i + 2)? as usize + 192)),
            255 => (i + 6, Some(be32(b, i + 2)? as usize)),
            _ => (i + 2, None),
        };
        return Some((c & 0x3f, ini, n.map(|n| ini.saturating_add(n))));
    }
    let (ini, n) = match c & 3 { 0 => (i + 2, Some(*b.get(i + 1)? as usize)), 1 => (i + 3, Some(be16(b, i + 1)? as usize)), 2 => (i + 5, Some(be32(b, i + 1)? as usize)), _ => (i + 1, None) };
    Some((c >> 2 & 15, ini, n.map(|n| ini.saturating_add(n))))
}
/// Un mensaje binario no tiene firma: solo se acepta si sus paquetes encajan hasta los datos cifrados.
pub fn pgp(b: &[u8]) -> Option<Cifra> {
    let simetrico = |x: u8| Some(match x { 1 => "IDEA", 2 => "3DES", 3 => "CAST5", 4 => "Blowfish", 7 => "AES de 128 bits", 8 => "AES de 192 bits", 9 => "AES de 256 bits", 10 => "Twofish", 11 => "Camellia de 128 bits", 12 => "Camellia de 192 bits", 13 => "Camellia de 256 bits", _ => return None });
    let (mut i, mut con, mut claves, mut contrasena) = (0, None, vec![], false);
    for _ in 0..64 {
        let (t, ini, sigue) = paquete_pgp(b, i)?;
        match t {
            1 => {
                let v = *b.get(ini)?;
                if ![3, 6].contains(&v) { return None }
                if v == 3 {
                    if !matches!(b.get(ini + 9)?, 1 | 2 | 16 | 18 | 25 | 26) { return None }
                    claves.push(b.get(ini + 1..ini + 9)?.iter().map(|x| format!("{x:02X}")).collect::<String>());
                }
            }
            3 => {
                if ![4, 5, 6].contains(b.get(ini)?) { return None }
                con = Some(simetrico(*b.get(ini + if b[ini] == 6 { 2 } else { 1 })?)?);
                contrasena = true;
            }
            9 | 18 | 20 if contrasena || !claves.is_empty() => {
                let quien = format!("la clave privada {}", claves.join(" o "));
                return cifra(con.map_or("PGP; el cifrado va dentro y solo lo ve quien tenga la clave".to_string(), |c| format!("PGP con {c}")), match (contrasena, claves.is_empty()) { (true, true) => CONTRASENA.into(), (true, false) => format!("la contraseña o {quien}"), _ => quien });
            }
            _ => return None,
        }
        i = sigue?;
    }
    None
}
/// Claves de PGP en binario: su primer paquete es una clave y el siguiente, uno de los que pueden seguirla.
pub fn claves_pgp(b: &[u8]) -> bool {
    let clave = |(t, i, sigue): (u8, usize, Option<usize>)| {
        let algoritmo = match b.get(i)? { 4 | 6 => b.get(i + 5)?, 3 => b.get(i + 7)?, _ => return None };
        ([5, 6].contains(&t) && matches!(algoritmo, 1..=3 | 16..=19 | 22 | 25..=28)).then_some(sigue?)
    };
    let sigue = paquete_pgp(b, 0).and_then(clave).and_then(|i| paquete_pgp(b, i));
    sigue.is_some_and(|x| [2, 5, 6, 7, 12, 13, 14, 17].contains(&x.0))
}
fn pdf(b: &[u8]) -> Option<Cifra> {
    let i = memmem::rfind(b, b"/Encrypt")?;
    // `/EncryptMetadata` está en el diccionario del cifrado, no lo anuncia.
    if b.get(i + 8).is_some_and(u8::is_ascii_alphabetic) { memmem::find(b, b"/Encrypt ")?; }
    let hay = |t: &[u8]| memmem::find(b, t).is_some();
    cifra(if hay(b"/AESV3") { "AES de 256 bits" } else if hay(b"/AESV2") { "AES de 128 bits" } else if hay(b"/V 1") || hay(b"/V 2") || hay(b"/CFM /V2") { "RC4" } else { "la cabecera no dice con qué de forma legible" }, "la contraseña del documento; algunos se abren sin ella y solo limitan imprimir o copiar")
}
fn zip(b: &[u8]) -> Option<Cifra> {
    let fin = memmem::rfind(&b[b.len().saturating_sub(65557)..], b"PK\x05\x06")? + b.len().saturating_sub(65557);
    let (mut i, mut n, mut total, mut modos) = (fin.checked_sub(le32(b, fin + 12)? as usize)?, 0, 0, std::collections::BTreeSet::new());
    while en(b, i, b"PK\x01\x02") {
        let (nombre, extra, nota) = (le16(b, i + 28)? as usize, le16(b, i + 30)? as usize, le16(b, i + 32)? as usize);
        total += 1;
        if le16(b, i + 8)? & 1 != 0 {
            n += 1;
            let e = b.get(i + 46 + nombre..i + 46 + nombre + extra).unwrap_or_default();
            let mut k = 0;
            let mut modo = "ZipCrypto, antiguo y débil";
            while let (Some(id), Some(l)) = (le16(e, k), le16(e, k + 2)) {
                if id == 0x9901 { modo = match e.get(k + 8) { Some(1) => "AES de 128 bits", Some(2) => "AES de 192 bits", _ => "AES de 256 bits" } }
                k += 4 + l as usize;
            }
            modos.insert(modo);
        }
        i += 46 + nombre + extra + nota;
    }
    if n == 0 { return None }
    cifra(format!("{n} de {total} archivos, con {}", modos.into_iter().collect::<Vec<_>>().join(" y ")), CONTRASENA)
}

// ---- Lo que no se reconoce ----

/// Bits por byte: 8 es lo más mezclado posible.
pub fn entropia(b: &[u8]) -> f64 {
    let mut n = [0usize; 256];
    b.iter().for_each(|c| n[*c as usize] += 1);
    let t = b.len().max(1) as f64;
    n.iter().filter(|x| **x > 0).map(|x| *x as f64 / t).map(|p| -p * p.log2()).sum()
}
/// ¿Tan mezclado como unos bytes al azar? Con pocos, el azar tampoco llega a 8: se compara con lo que daría.
fn mezclado(b: &[u8]) -> bool {
    let azar = 8.0 - 255.0 / (2.0 * b.len().max(1) as f64 * std::f64::consts::LN_2);
    b.len() >= 1024 && entropia(b) > azar - 0.1
}
fn numero(x: f64) -> String { format!("{x:.1}").replace('.', ",") }

/// Lo que se ve en un archivo sin formato conocido, y una conclusión que no pasa de ahí.
pub struct Visto { pub pistas: Vec<String>, pub conclusion: &'static str }
pub fn mirar(b: &[u8]) -> Visto {
    let hexa = b.iter().take(16).map(|c| format!("{c:02x}")).collect::<Vec<_>>().join(" ");
    let letras: String = b.iter().take(16).map(|c| if c.is_ascii_graphic() { *c as char } else { '.' }).collect();
    let mut pistas = vec![format!("empieza por {hexa} ({letras})")];
    // Hasta ocho zonas, y ninguna tan pequeña que no diga nada.
    let zonas: Vec<&[u8]> = b.chunks(b.len().div_ceil(8).max(4096)).collect();
    let v: Vec<f64> = zonas.par_iter().map(|z| entropia(z)).collect();
    if zonas.len() == 1 { pistas.push(format!("entropía de {} bits por byte, de 8", numero(v[0]))) }
    else { pistas.push(format!("entropía por zonas, de principio a fin, en bits por byte: {}", v.iter().map(|x| numero(*x)).collect::<Vec<_>>().join("  "))) }
    let hallados = dentro(b, 9);
    if !hallados.is_empty() {
        let mas = if hallados.len() > 8 { ", y más" } else { "" };
        pistas.push(format!("dentro hay firmas conocidas: {}{mas}", hallados.iter().take(8).map(|(i, f)| format!("{} en 0x{i:x}", f.nombre)).collect::<Vec<_>>().join(", ")));
    }
    if b.len() > POR_DENTRO { pistas.push(format!("solo se han buscado firmas en los primeros {} MB", POR_DENTRO >> 20)) }
    let (si, no): (Vec<&[u8]>, Vec<&[u8]>) = zonas.iter().filter(|z| z.len() >= 1024).partition(|z| mezclado(z));
    let conclusion = if b.len() < 1024 { "no se reconoce, y es demasiado pequeño para decir algo más" }
        else if no.is_empty() { "parece cifrado o comprimido: por su contenido no se puede distinguir" }
        else if si.is_empty() { "no se reconoce; tiene estructura, así que no parece cifrado entero" }
        else { "no se reconoce; unas zonas parecen cifradas o comprimidas, que no se distinguen, y otras no" };
    Visto { pistas, conclusion }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes al azar, siempre los mismos.
    fn azar(n: usize) -> Vec<u8> {
        let mut x = 0x2545_f491_4f6c_dd1du64;
        (0..n).map(|_| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 32) as u8 }).collect()
    }
    #[test]
    fn la_tabla_es_coherente() {
        for f in FIRMAS {
            assert!(!f.fuente.is_empty() && !f.que_hacer.is_empty(), "{}", f.nombre);
            // Dos o tres bytes salen por azar cada pocos megas.
            assert!(f.bytes.len() >= 4 || f.prueba.is_some(), "{}: firma corta sin otra comprobación", f.nombre);
        }
        for (i, f) in FIRMAS.iter().enumerate() {
            for g in &FIRMAS[..i] {
                // Una anterior igual o más corta, y sin más condiciones, no dejaría llegar a esta.
                assert!(!(g.desde == f.desde && g.prueba.is_none() && f.bytes.starts_with(g.bytes)), "{} tapa a {}", g.nombre, f.nombre);
            }
        }
    }
    #[test]
    fn una_firma_corta_sola_no_basta() {
        for m in [&b"BM"[..], b"\x1f\x8b", b"\x1f\x9d", b"\x60\xea", b"MZ", b"BZh", b"ID3", b"\xff\xd8\xff", b"AES"] {
            let mut b = azar(4096);
            b[..m.len()].copy_from_slice(m);
            b[m.len()..m.len() + 16].fill(0xee);
            assert!(de(&b).is_none(), "{m:x?}: {:?}", de(&b).map(|f| f.nombre));
        }
        let mut b = azar(4096);
        b[..10].copy_from_slice(b"\x1f\x8b\x08\0\0\0\0\0\0\x03");
        assert_eq!(de(&b).unwrap().nombre, "GZIP");
    }
    #[test]
    fn lo_desconocido_se_describe_sin_inventar() {
        assert_eq!(mirar(&azar(200_000)).conclusion, "parece cifrado o comprimido: por su contenido no se puede distinguir");
        assert!(mirar(&azar(100)).conclusion.contains("demasiado pequeño"));
        let claro: Vec<u8> = (0..60_000u32).flat_map(|i| (i / 7).to_le_bytes()).collect();
        assert!(mirar(&claro).conclusion.contains("no parece cifrado"));
        let mut b = claro.clone();
        b.extend(azar(200_000));
        b[250_000..250_016].copy_from_slice(b"SQLite format 3\0");
        let v = mirar(&b);
        assert!(v.conclusion.contains("unas zonas"), "{}", v.conclusion);
        assert!(v.pistas.iter().any(|p| p.contains("SQLite en 0x3d090")), "{:?}", v.pistas);
        // En datos al azar no se «encuentra» nada.
        assert!(dentro(&azar(8 << 20), 9).is_empty());
        mirar(&[]);
    }
    #[test]
    fn una_cabecera_cortada_no_hace_fallar() {
        let mut casos: Vec<Vec<u8>> = FIRMAS.iter().map(|f| { let mut b = vec![0; f.desde]; b.extend(f.bytes); b.extend([0xff; 40]); b }).collect();
        casos.extend([b"\x85\x01\x0c\x03".to_vec(), b"\xff\xff\xff\xff\xff\xff".to_vec(), vec![0xc3; 30], b"PK\x05\x06\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff".to_vec()]);
        for b in casos { for n in 0..=b.len() { let _ = (de(&b[..n]), cifrado(&b[..n])); } }
    }
}
