//! Clases con interés propio, leídas con su descripción si el archivo la trae y, si no, con el orden de campos de cada versión.
//! Sin descripción, una lectura solo vale si consume el objeto entero: así un cambio de versión da error y no datos falsos.
use super::arbol::CRUDO;
use super::serie::Ref;
use crate::util::*;
use lev_recursos::textura::{self as t, Canal, Pixel};
use serde_json::Value;

/// Datos dentro del objeto o en otro archivo (.resS, .resource).
#[derive(Clone, Debug, PartialEq)]
pub enum Datos<'a> {
    Aqui(&'a [u8]),
    Fuera { ruta: String, pos: u64, largo: u64 },
}
#[derive(Debug)]
pub struct Textura<'a> {
    pub nombre: String,
    pub ancho: usize,
    pub alto: usize,
    pub formato: i32,
    /// Para qué se usa: `NORMALES` o cualquier otra cosa.
    pub uso: i32,
    pub datos: Datos<'a>,
}
/// Mapa de normales con dos componentes: x en el rojo por el alfa e y en el verde, como dice la guía de sombreadores de Unity.
const NORMALES: [i32; 2] = [3, 10];
#[derive(Debug)]
pub struct Sonido<'a> {
    pub nombre: String,
    pub datos: Datos<'a>,
}
#[derive(Debug)]
pub struct Guion {
    pub clase: String,
    pub espacio: String,
    pub ensamblado: String,
}
pub type Version = (u32, u32);

pub fn version(t: &str) -> Version {
    let mut p = t.split(|c: char| !c.is_ascii_digit()).map(|x| x.parse().unwrap_or(0));
    (p.next().unwrap_or(0), p.next().unwrap_or(0))
}
fn todo<T>(l: &Lector, v: T) -> Res<T> {
    if l.queda() == 0 { Ok(v) } else { Err(format!("orden de campos desconocido (sobran {} bytes)", l.queda())) }
}
fn nombre(l: &mut Lector) -> Res<String> {
    let t = l.texto()?;
    l.alinea(4);
    Ok(t)
}
fn aqui<'a>(l: &mut Lector<'a>) -> Res<&'a [u8]> {
    let d = l.bloque()?;
    l.alinea(4);
    Ok(d)
}
pub fn referencia(l: &mut Lector) -> Res<Ref> {
    Ok(Ref { archivo: l.i32()?, id: l.i64()? })
}

pub fn texto<'a>(mut l: Lector<'a>) -> Res<(String, &'a [u8])> {
    let v = (nombre(&mut l)?, aqui(&mut l)?);
    todo(&l, v)
}
pub fn guion(mut l: Lector) -> Res<Guion> {
    nombre(&mut l)?;
    l.i32()?;
    l.bytes(16)?;
    let g = Guion { clase: nombre(&mut l)?, espacio: nombre(&mut l)?, ensamblado: nombre(&mut l)? };
    // Los más antiguos cierran con un booleano.
    if l.queda() > 0 && l.queda() <= 4 {
        l.i = l.b.len();
    }
    todo(&l, g)
}
/// ResourceManager: rutas de la carpeta Resources.
/// Detrás hay una lista de dependencias que no interesa.
pub fn gestor_inicio(mut l: Lector) -> Vec<(String, Ref)> {
    gestor(&mut l).unwrap_or_default()
}
fn gestor(l: &mut Lector) -> Res<Vec<(String, Ref)>> {
    let mut v = vec![];
    for _ in 0..l.cuenta(16)? {
        v.push((nombre(l)?, referencia(l)?));
    }
    Ok(v)
}
/// AssetBundle: rutas originales de lo que contiene.
pub fn indice(mut l: Lector) -> Res<Vec<(String, Ref)>> {
    nombre(&mut l)?;
    for _ in 0..l.cuenta(12)? {
        referencia(&mut l)?;
    }
    let mut v = vec![];
    for _ in 0..l.cuenta(24)? {
        let n = nombre(&mut l)?;
        l.bytes(8)?;
        v.push((n, referencia(&mut l)?));
    }
    Ok(v)
}
pub fn sonido<'a>(mut l: Lector<'a>, v: Version) -> Res<Sonido<'a>> {
    if v < (5, 0) {
        return Err("sonido de una versión anterior a Unity 5".into());
    }
    let nombre = nombre(&mut l)?;
    l.bytes(20)?;
    l.u8()?;
    l.alinea(4);
    l.i32()?;
    l.bytes(3)?;
    l.alinea(4);
    let ruta = self::nombre(&mut l)?;
    let (pos, largo) = (l.u64()?, l.u64()?);
    l.i32()?;
    l.alinea(4);
    todo(&l, Sonido { nombre, datos: Datos::Fuera { ruta, pos, largo } })
}
pub fn textura<'a>(l: Lector<'a>, v: Version, china: bool) -> Res<Textura<'a>> {
    // La edición china no siempre se delata en la versión del archivo.
    textura_de(l.clone(), v, china).or_else(|e| if china { Err(e) } else { textura_de(l, v, true).map_err(|_| e) })
}
fn textura_de<'a>(mut l: Lector<'a>, v: Version, china: bool) -> Res<Textura<'a>> {
    let nombre = nombre(&mut l)?;
    // Formato de reserva, reducción de reserva y canal alfa opcional: desde 2023.2 solo queda el último.
    if v >= (2023, 2) {
        l.bytes(1)?;
        l.alinea(4);
    } else if v >= (2017, 3) {
        l.i32()?;
        l.bytes(if v >= (2020, 2) { 2 } else { 1 })?;
        l.alinea(4);
    }
    let (ancho, alto) = (us(l.i32()?)?, us(l.i32()?)?);
    l.u32()?;
    if v >= (2020, 1) {
        l.i32()?;
    }
    let formato = l.i32()?;
    if v < (5, 2) {
        l.bytes(1)?;
    } else {
        l.i32()?;
    }
    l.u8()?;
    if v >= (2020, 1) {
        l.u8()?;
    }
    if v >= (2019, 3) {
        l.u8()?;
    }
    if ((3, 0)..(5, 5)).contains(&v) {
        // «Lectura permitida» existió hasta Unity 5.4.
        l.u8()?;
    }
    if v >= (2022, 2) {
        l.alinea(4);
        self::nombre(&mut l)?;
    }
    if v >= (2018, 2) {
        l.u8()?;
        l.alinea(4);
        l.i32()?;
    }
    l.alinea(4);
    // Imágenes, dimensión, filtro, anisotropía, sesgo, modos de repetición (tres desde 2017) y uso como mapa de luz.
    l.bytes(4 * if v >= (2017, 1) { 8 } else { 6 })?;
    let uso = l.i32()?;
    if v >= (3, 5) {
        l.i32()?;
    }
    if v >= (2020, 2) {
        aqui(&mut l)?;
    }
    let d = aqui(&mut l)?;
    let mut datos = Datos::Aqui(d);
    if v >= (5, 3) {
        let pos = if v >= (2020, 1) { l.u64()? } else { l.u32()? as u64 };
        let largo = l.u32()? as u64;
        let ruta = self::nombre(&mut l)?;
        if d.is_empty() && !ruta.is_empty() {
            datos = Datos::Fuera { ruta, pos, largo };
        }
    }
    // La edición china añade el tamaño y el GUID originales.
    if china && l.queda() == 24 {
        l.bytes(24)?;
    }
    todo(&l, Textura { nombre, ancho, alto, formato, uso, datos })
}

// ------------------------------------------------------------------ con descripción de campos

/// Un `PPtr`; nulo si no está.
pub fn referencia_de(v: &Value) -> Ref {
    Ref { archivo: v["m_FileID"].as_i64().unwrap_or(0) as i32, id: v["m_PathID"].as_i64().unwrap_or(0) }
}
pub struct Campos<'a, 'b> {
    pub v: &'b Value,
    pub crudos: &'b [&'a [u8]],
}
impl<'a> Campos<'a, '_> {
    pub fn num(&self, k: &str) -> Res<i64> {
        self.v[k].as_i64().ok_or_else(|| format!("falta el campo {k}"))
    }
    pub fn txt(&self, k: &str) -> String {
        self.v[k].as_str().unwrap_or_default().into()
    }
    pub fn crudo(&self, v: &Value) -> Option<&'a [u8]> {
        self.crudos.get(v[CRUDO].as_u64()? as usize).copied()
    }
    fn fuera(&self, k: &str, claves: [&str; 3]) -> Option<Datos<'a>> {
        let s = &self.v[k];
        let ruta = s[claves[0]].as_str().filter(|r| !r.is_empty())?;
        Some(Datos::Fuera { ruta: ruta.into(), pos: s[claves[1]].as_u64()?, largo: s[claves[2]].as_u64()? })
    }
    pub fn textura(&self) -> Res<Textura<'a>> {
        let d = self.crudo(&self.v["image data"]).unwrap_or_default();
        let datos = if d.is_empty() { self.fuera("m_StreamData", ["path", "offset", "size"]).unwrap_or(Datos::Aqui(d)) } else { Datos::Aqui(d) };
        Ok(Textura { nombre: self.txt("m_Name"), ancho: us(self.num("m_Width")?)?, alto: us(self.num("m_Height")?)?, formato: self.num("m_TextureFormat").or_else(|_| self.num("m_Format"))? as i32, uso: self.num("m_LightmapFormat").unwrap_or(0) as i32, datos })
    }
    pub fn sonido(&self) -> Res<Sonido<'a>> {
        let datos = self.fuera("m_Resource", ["m_Source", "m_Offset", "m_Size"]).or_else(|| self.crudo(&self.v["m_AudioData"]).map(Datos::Aqui)).ok_or("sonido sin datos")?;
        Ok(Sonido { nombre: self.txt("m_Name"), datos })
    }
    /// `m_StreamData` de una malla o de una textura.
    pub fn aparte(&self) -> Option<Datos<'a>> {
        self.fuera("m_StreamData", ["path", "offset", "size"])
    }
    pub fn video(&self) -> Res<Sonido<'a>> {
        let datos = self.fuera("m_ExternalResources", ["m_Source", "m_Offset", "m_Size"]).ok_or("vídeo sin datos")?;
        Ok(Sonido { nombre: self.txt("m_Name"), datos })
    }
    pub fn fuente(&self) -> Option<Vec<u8>> {
        let d = &self.v["m_FontData"];
        self.crudo(d).map(<[u8]>::to_vec).or_else(|| d.as_array()?.iter().map(|x| x.as_i64().map(|x| x as u8)).collect())
    }
    pub fn guion(&self) -> Guion {
        Guion { clase: self.txt("m_ClassName"), espacio: self.txt("m_Namespace"), ensamblado: self.txt("m_AssemblyName") }
    }
    pub fn indice(&self) -> Vec<(String, Ref)> {
        let uno = |e: &Value| {
            let p = if e["second"]["asset"].is_object() { &e["second"]["asset"] } else { &e["second"] };
            Some((e["first"].as_str()?.to_string(), Ref { archivo: p["m_FileID"].as_i64()? as i32, id: p["m_PathID"].as_i64()? }))
        };
        self.v["m_Container"].as_array().into_iter().flatten().filter_map(uno).collect()
    }
}

/// Formato de los píxeles. El error vacío es el de una textura con compresión Crunch.
fn pixel(formato: i32) -> Res<Pixel> {
    use Pixel::*;
    let plano = |c, o| Ok(Plano(c, o));
    let astc = |k: i32| [4u8, 5, 6, 8, 10, 12].get(k as usize).map(|n| Astc(*n, *n)).ok_or_else(|| "ASTC desconocido".to_string());
    match formato {
        1 => plano(Canal::U8, &[3]),
        2 => Ok(P16([(8, 4), (4, 4), (0, 4), (12, 4)])),
        3 => plano(Canal::U8, &[0, 1, 2]),
        4 => Ok(t::RGBA8),
        5 => plano(Canal::U8, &[3, 0, 1, 2]),
        7 => Ok(t::RGB565),
        9 => plano(Canal::U16, &[0]),
        10 => Ok(Bc1),
        12 => Ok(Bc3),
        13 => Ok(P16([(12, 4), (8, 4), (4, 4), (0, 4)])),
        14 => Ok(t::BGRA8),
        15 => plano(Canal::F16, &[0]),
        16 => plano(Canal::F16, &[0, 1]),
        17 => plano(Canal::F16, &[0, 1, 2, 3]),
        18 => plano(Canal::F32, &[0]),
        19 => plano(Canal::F32, &[0, 1]),
        20 => plano(Canal::F32, &[0, 1, 2, 3]),
        24 => Ok(Bc6h { signo: false }),
        25 => Ok(Bc7),
        26 => Ok(Bc4),
        27 => Ok(Bc5),
        28 | 29 | 64 | 65 => Err(String::new()),
        34 => Ok(Etc1),
        41 | 42 => Ok(EacR { signo: formato == 42 }),
        43 | 44 => Ok(EacRg { signo: formato == 44 }),
        45 => Ok(Etc2),
        46 => Ok(Etc2A1),
        47 => Ok(Etc2A8),
        48..=53 => astc(formato - 48),
        54..=59 => astc(formato - 54),
        62 => plano(Canal::U8, &[0, 1]),
        63 => plano(Canal::U8, &[0]),
        72 => plano(Canal::U16, &[0, 1]),
        73 => plano(Canal::U16, &[0, 1, 2]),
        74 => plano(Canal::U16, &[0, 1, 2, 3]),
        n => Err(format!("formato de textura {n} sin conversión")),
    }
}
/// De la numeración `GraphicsFormat`, que las listas y los volúmenes usan desde 2019, a la de `TextureFormat`.
pub fn de_grafico(n: i32) -> Res<i32> {
    Ok(match n {
        1 | 5 => 63,
        2 | 6 => 62,
        3 | 7 => 3,
        4 | 8 => 4,
        21 => 9,
        22 => 72,
        24 => 74,
        45 => 15,
        46 => 16,
        48 => 17,
        49 => 18,
        50 => 19,
        52 => 20,
        57 | 59 => 14,
        96 | 97 => 10,
        100 | 101 => 12,
        102 => 26,
        104 => 27,
        106 => 24,
        108 | 109 => 25,
        118 => 34,
        119 | 120 => 45,
        121 | 122 => 46,
        123 | 124 => 47,
        125 | 126 => 41 + n - 125,
        127 | 128 => 43 + n - 127,
        129..=140 => 48 + (n - 129) / 2,
        _ => return Err(format!("formato gráfico {n} sin conversión")),
    })
}
/// Las imágenes de una textura de varias capas: las caras de un cubo, una lista o los cortes de un volumen.
pub fn capas(x: &Textura, d: &[u8], n: usize, volumen: bool) -> Res<Vec<Vec<u8>>> {
    if n == 0 || n > 4096 { return Err(format!("textura de {n} capas")) }
    // Cada cara lleva seguidos todos sus niveles; en un volumen van primero todos los cortes del mayor.
    let paso = if volumen { pixel(x.formato).map_err(|e| if e.is_empty() { "volumen con Crunch".into() } else { e })?.tamano(x.ancho, x.alto)? } else { d.len() / n };
    if x.ancho.saturating_mul(x.alto).saturating_mul(n) > TOPE / 4 { return Err("textura demasiado grande".into()) }
    (0..n).map(|k| decodificar(x, tramo(d, k * paso, paso)?)).collect()
}
/// Imagen RGBA del primer nivel, ya con la primera fila arriba (Unity la guarda abajo).
pub fn decodificar(x: &Textura, d: &[u8]) -> Res<Vec<u8>> {
    let mut v = match pixel(x.formato) {
        Ok(f) => t::decodificar(f, x.ancho, x.alto, d)?,
        Err(e) if e.is_empty() => t::crunch(d, x.ancho, x.alto, true)?,
        Err(e) => return Err(e),
    };
    let fila = x.ancho * 4;
    let (a, b) = v.split_at_mut(x.alto / 2 * fila);
    let sobra = if x.alto % 2 == 1 { fila } else { 0 };
    for (p, q) in a.chunks_mut(fila).zip(b[sobra..].chunks_mut(fila).rev()) {
        p.swap_with_slice(q);
    }
    if NORMALES.contains(&x.uso) {
        for p in v.as_chunks_mut::<4>().0 { (p[0], p[3]) = ((p[0] as u16 * p[3] as u16 / 255) as u8, 255) }
        normales(&mut v);
    }
    Ok(v)
}

/// Banco FSB5 de una sola pista: PCM a WAV, MPEG a MP3 y Vorbis a Ogg. Devuelve la extensión y los datos.
pub fn fsb(b: &[u8]) -> Res<(&'static str, Vec<u8>)> {
    let mut l = Lector::nuevo(b, false);
    if l.bytes(4)? != b"FSB5" {
        return Err("no es un banco FSB5".into());
    }
    let (v, n, cab, nombres, largo, modo) = (l.u32()?, l.u32()?, l.u32()? as usize, l.u32()? as usize, l.u32()? as usize, l.u32()?);
    if n != 1 {
        return Err(format!("banco con {n} pistas"));
    }
    l.i = if v == 0 { 64 } else { 60 };
    let base = l.i;
    let h = l.u64()?;
    let mut hz = [4000, 8000, 11000, 11025, 16000, 22050, 24000, 32000, 44100, 48000, 96000].get((h >> 1 & 15) as usize).copied().unwrap_or(0u32);
    let mut canales = [1u16, 2, 6, 8][(h >> 5 & 3) as usize];
    let mut codigos = None;
    let mut sigue = h & 1 != 0;
    while sigue {
        let c = l.u32()?;
        sigue = c & 1 != 0;
        let mut x = Lector::nuevo(l.bytes((c >> 1 & 0xff_ffff) as usize)?, false);
        match c >> 25 {
            1 => canales = x.u8()? as u16,
            2 => hz = x.u32()?,
            11 => codigos = Some(x.u32()?),
            _ => {}
        }
    }
    let d = tramo(b, base.saturating_add(cab).saturating_add(nombres), largo)?;
    let bits = match modo {
        1 => 8u16,
        2 => 16,
        3 => 24,
        4 | 5 => 32,
        11 => return Ok(("mp3", d.to_vec())),
        15 => return Ok(("ogg", super::vorbis::ogg(d, canales, hz, h >> 34, codigos.ok_or("Vorbis de FMOD sin decir su cabecera de códigos")?)?)),
        n => return Err(format!("códec {n} de FMOD sin conversión")),
    };
    let marco = canales as usize * bits as usize / 8;
    let n = (h >> 34) as usize * marco;
    let d = if n <= d.len() { &d[..n] } else { d };
    let mut w = b"RIFF".to_vec();
    w.extend((36 + d.len() as u32).to_le_bytes());
    w.extend(b"WAVEfmt \x10\0\0\0");
    w.extend(if modo == 5 { 3u16 } else { 1 }.to_le_bytes());
    w.extend(canales.to_le_bytes());
    w.extend(hz.to_le_bytes());
    w.extend((hz.saturating_mul(marco as u32)).to_le_bytes());
    w.extend((marco as u16).to_le_bytes());
    w.extend(bits.to_le_bytes());
    w.extend(b"data");
    w.extend((d.len() as u32).to_le_bytes());
    w.extend(d);
    Ok(("wav", w))
}

/// Nombre de las clases nativas más comunes.
pub fn nombre_clase(id: i32) -> String {
    let n = match id {
        1 => "GameObject", 2 => "Component", 3 => "LevelGameManager", 4 => "Transform", 5 => "TimeManager", 11 => "AudioManager", 13 => "InputManager", 19 => "Physics2DSettings", 20 => "Camera", 21 => "Material", 23 => "MeshRenderer",
        25 => "Renderer", 27 => "Texture", 28 => "Texture2D", 29 => "OcclusionCullingSettings", 30 => "GraphicsSettings", 33 => "MeshFilter", 41 => "OcclusionPortal", 43 => "Mesh", 45 => "Skybox", 47 => "QualitySettings", 48 => "Shader",
        49 => "TextAsset", 50 => "Rigidbody2D", 53 => "Collider2D", 54 => "Rigidbody", 55 => "PhysicsManager", 56 => "Collider", 57 => "Joint", 58 => "CircleCollider2D", 59 => "HingeJoint", 60 => "PolygonCollider2D", 61 => "BoxCollider2D",
        62 => "PhysicsMaterial2D", 64 => "MeshCollider", 65 => "BoxCollider", 66 => "CompositeCollider2D", 68 => "EdgeCollider2D", 70 => "CapsuleCollider2D", 72 => "ComputeShader", 74 => "AnimationClip", 75 => "ConstantForce",
        78 => "TagManager", 81 => "AudioListener", 82 => "AudioSource", 83 => "AudioClip", 84 => "RenderTexture", 86 => "CustomRenderTexture", 89 => "Cubemap", 90 => "Avatar", 91 => "AnimatorController", 93 => "RuntimeAnimatorController",
        94 => "ShaderNameRegistry", 95 => "Animator", 96 => "TrailRenderer", 98 => "DelayedCallManager", 102 => "TextMesh", 104 => "RenderSettings", 108 => "Light", 111 => "Animation", 114 => "MonoBehaviour", 115 => "MonoScript",
        116 => "MonoManager", 117 => "Texture3D", 119 => "Projector", 120 => "LineRenderer", 121 => "Flare", 123 => "LensFlare", 124 => "FlareLayer", 126 => "NavMeshProjectSettings", 128 => "Font", 129 => "PlayerSettings", 134 => "PhysicsMaterial",
        135 => "SphereCollider", 136 => "CapsuleCollider", 137 => "SkinnedMeshRenderer", 141 => "BuildSettings", 142 => "AssetBundle", 143 => "CharacterController", 146 => "WheelCollider", 147 => "ResourceManager", 150 => "PreloadData",
        152 => "MovieTexture", 154 => "TerrainCollider", 156 => "TerrainData", 157 => "LightmapSettings", 158 => "WebCamTexture", 162 => "EditorSettings", 171 => "SparseTexture", 180 => "AudioReverbZone", 182 => "WindZone", 183 => "Cloth",
        187 => "Texture2DArray", 188 => "CubemapArray", 192 => "OcclusionArea", 195 => "NavMeshAgent", 196 => "NavMeshSettings", 198 => "ParticleSystem", 199 => "ParticleSystemRenderer", 200 => "ShaderVariantCollection", 205 => "LODGroup",
        206 => "BlendTree", 208 => "NavMeshObstacle", 210 => "SortingGroup", 212 => "SpriteRenderer", 213 => "Sprite", 215 => "ReflectionProbe", 218 => "Terrain", 220 => "LightProbeGroup", 221 => "AnimatorOverrideController",
        222 => "CanvasRenderer", 223 => "Canvas", 224 => "RectTransform", 225 => "CanvasGroup", 226 => "BillboardAsset", 227 => "BillboardRenderer", 238 => "NavMeshData", 240 => "AudioMixer", 241 => "AudioMixerController",
        243 => "AudioMixerGroupController", 244 => "AudioMixerEffectController", 245 => "AudioMixerSnapshotController", 258 => "LightProbes", 271 => "SampleClip", 272 => "AudioMixerSnapshot", 273 => "AudioMixerGroup",
        290 => "AssetBundleManifest", 300 => "RuntimeInitializeOnLoadManager", 310 => "UnityConnectSettings", 319 => "AvatarMask", 320 => "PlayableDirector", 328 => "VideoPlayer", 329 => "VideoClip", 330 => "ParticleSystemForceField",
        331 => "SpriteMask", 363 => "OcclusionCullingData", 850595691 => "LightingSettings", 687078895 => "SpriteAtlas", 1839735485 => "Tilemap", 483693784 => "TilemapRenderer", 2083778819 => "LocalizationAsset", 156049354 => "Grid",
        2058629509 => "VisualEffectAsset", 2083052967 => "VisualEffect", 73398921 => "VFXRenderer", 1953259897 => "TerrainLayer",
        _ => return format!("clase {id}"),
    };
    n.into()
}
/// GameObject sin descripción: componentes, capa y nombre.
pub fn nombre_objeto(mut l: Lector) -> Res<String> {
    let n = l.cuenta(12)?;
    l.bytes(n * 12 + 4)?;
    nombre(&mut l)
}
/// Clases cuyo primer campo es `m_Name`.
pub fn empieza_por_nombre(c: i32) -> bool {
    matches!(c, 21 | 43 | 72 | 74 | 84 | 86 | 89 | 90 | 91 | 117 | 134 | 62 | 156 | 187 | 188 | 200 | 213 | 221 | 238 | 240..=245 | 272 | 273 | 319 | 329 | 687078895 | 1953259897)
}
pub fn primer_nombre(mut l: Lector) -> Res<String> {
    nombre(&mut l)
}
