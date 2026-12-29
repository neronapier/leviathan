//! TypeTree: la descripción de los campos que acompaña a los paquetes. Con ella se lee cualquier objeto.
use crate::util::*;
use serde_json::{Map, Value};

#[derive(Clone, Debug)]
pub struct Nodo {
    pub nivel: u8,
    pub tipo: String,
    pub nombre: String,
    pub vector: bool,
    pub alinea: bool,
}

/// Nombres comunes que Unity no guarda en cada archivo. La posición de cada uno es la suma de los anteriores.
const COMUNES: &str = "AABB AnimationClip AnimationCurve AnimationState Array Base BitField bitset bool char ColorRGBA Component data deque double dynamic_array FastPropertyName first float Font GameObject Generic_Mono GradientNEW GUID GUIStyle int list long_long map Matrix4x4f MdFour MonoBehaviour MonoScript m_ByteSize m_Curve m_EditorClassIdentifier m_EditorHideFlags m_Enabled m_ExtensionPtr m_GameObject m_Index m_IsArray m_IsStatic m_MetaFlag m_Name m_ObjectHideFlags m_PrefabInternal m_PrefabParentObject m_Script m_StaticEditorFlags m_Type m_Version Object pair PPtr<Component> PPtr<GameObject> PPtr<Material> PPtr<MonoBehaviour> PPtr<MonoScript> PPtr<Object> PPtr<Prefab> PPtr<Sprite> PPtr<TextAsset> PPtr<Texture> PPtr<Texture2D> PPtr<Transform> Prefab Quaternionf Rectf RectInt RectOffset second set short size SInt16 SInt32 SInt64 SInt8 staticvector string TextAsset TextMesh Texture Texture2D Transform TypelessData UInt16 UInt32 UInt64 UInt8 unsigned_int unsigned_long_long unsigned_short vector Vector2f Vector3f Vector4f m_ScriptingClassIdentifier Gradient Type* int2_storage int3_storage BoundsInt m_CorrespondingSourceObject m_PrefabInstance m_PrefabAsset FileSize Hash128 RenderingLayerMask fixed_array EntityId LoadableObjectId LoadableSceneId";
/// Los que llevan guion bajo de verdad; en los demás representa un espacio.
fn comun(pos: usize) -> Option<String> {
    let mut i = 0;
    for t in COMUNES.split(' ') {
        if i == pos {
            return Some(if ["Generic_Mono", "long_long", "unsigned_int", "unsigned_long_long", "unsigned_short"].contains(&t) { t.replace('_', " ") } else { t.into() });
        }
        i += t.len() + 1;
    }
    None
}

pub fn leer(l: &mut Lector, formato: u32) -> Res<Vec<Nodo>> {
    if formato < 12 && formato != 10 {
        let mut v = vec![];
        recursivo(l, &mut v, 0)?;
        return Ok(v);
    }
    let paso = if formato >= 19 { 32 } else { 24 };
    let n = l.cuenta(paso)?;
    let largo = us(l.i32()?)?;
    let mut x = Lector { b: l.bytes(n * paso)?, i: 0, grande: l.grande };
    let textos = l.bytes(largo)?;
    let nombre = |p: u32| -> Res<String> {
        if p >> 31 == 1 {
            return Ok(comun(p as usize & 0x7fff_ffff).unwrap_or_else(|| format!("común_{}", p & 0x7fff_ffff)));
        }
        Lector { b: textos, i: p as usize, grande: false }.cadena0()
    };
    (0..n).map(|k| {
        x.i = k * paso + 2;
        let (nivel, marcas, t, m) = (x.u8()?, x.u8()?, x.u32()?, x.u32()?);
        x.i += 8;
        Ok(Nodo { nivel, tipo: nombre(t)?, nombre: nombre(m)?, vector: marcas & 1 != 0, alinea: x.u32()? & 0x4000 != 0 })
    }).collect()
}
fn recursivo(l: &mut Lector, v: &mut Vec<Nodo>, nivel: u8) -> Res<()> {
    if nivel > 60 {
        return Err("árbol de tipos demasiado profundo".into());
    }
    let (tipo, nombre) = (l.cadena0()?, l.cadena0()?);
    l.i32()?;
    l.i32()?;
    let vector = l.i32()? != 0;
    l.i32()?;
    let alinea = l.i32()? & 0x4000 != 0;
    v.push(Nodo { nivel, tipo, nombre, vector, alinea });
    for _ in 0..l.cuenta(30)? {
        recursivo(l, v, nivel + 1)?;
    }
    Ok(())
}

/// Lee un objeto entero. Los bytes crudos (`TypelessData` y vectores de UInt8) van a `crudos` y en el valor queda su índice.
pub struct Lectura<'n, 'a> {
    pub nodos: &'n [Nodo],
    pub crudos: Vec<&'a [u8]>,
    /// Valores que aún se admiten: frena los objetos dañados que declaran arreglos enormes.
    pub saldo: usize,
}
pub const CRUDO: &str = "$bytes";
impl<'n, 'a> Lectura<'n, 'a> {
    pub fn nueva(nodos: &'n [Nodo], largo: usize) -> Self {
        Lectura { nodos, crudos: vec![], saldo: largo.saturating_mul(4).saturating_add(10_000) }
    }
    pub fn objeto(&mut self, l: &mut Lector<'a>) -> Res<Value> {
        if self.nodos.is_empty() {
            return Err("sin descripción de campos".into());
        }
        let v = self.valor(l, 0)?;
        if l.queda() != 0 { Err(format!("sobran {} bytes al leer el objeto", l.queda())) } else { Ok(v) }
    }
    /// Posición del siguiente nodo que no cuelga de `k`.
    fn fin(&self, k: usize) -> usize {
        let n = self.nodos[k].nivel;
        self.nodos[k + 1..].iter().position(|x| x.nivel <= n).map_or(self.nodos.len(), |p| k + 1 + p)
    }
    fn valor(&mut self, l: &mut Lector<'a>, k: usize) -> Res<Value> {
        self.saldo = self.saldo.checked_sub(1).ok_or("el objeto declara demasiados valores")?;
        let nodos = self.nodos;
        let n = &nodos[k];
        let mut alinea = n.alinea;
        let v: Value = match n.tipo.as_str() {
            "SInt8" => (l.u8()? as i8).into(),
            "UInt8" | "char" => l.u8()?.into(),
            "bool" => (l.u8()? != 0).into(),
            "SInt16" | "short" => l.i16()?.into(),
            "UInt16" | "unsigned short" => l.u16()?.into(),
            "SInt32" | "int" => l.i32()?.into(),
            "UInt32" | "unsigned int" | "Type*" => l.u32()?.into(),
            "SInt64" | "long long" => l.i64()?.into(),
            "UInt64" | "unsigned long long" | "FileSize" => l.u64()?.into(),
            "float" => decimal(&l.f32()?.to_string()),
            "double" => decimal(&l.f64()?.to_string()),
            "string" => {
                alinea |= nodos.get(k + 1).is_some_and(|x| x.alinea);
                l.texto()?.into()
            }
            "TypelessData" => {
                let b = l.bloque()?;
                self.crudo(b)
            }
            _ if nodos.get(k + 1).is_some_and(|x| x.vector && x.nivel == n.nivel + 1) => {
                alinea |= nodos[k + 1].alinea;
                self.vector(l, k + 1)?
            }
            _ if n.vector => self.vector(l, k)?,
            _ => {
                let (mut h, fin, mut m) = (k + 1, self.fin(k), Map::new());
                while h < fin {
                    let v = self.valor(l, h)?;
                    m.insert(nodos[h].nombre.clone(), v);
                    h = self.fin(h);
                }
                m.into()
            }
        };
        if alinea {
            l.alinea(4);
        }
        Ok(v)
    }
    fn crudo(&mut self, b: &'a [u8]) -> Value {
        self.crudos.push(b);
        Value::Object([(CRUDO.to_string(), Value::from(self.crudos.len() - 1))].into_iter().collect())
    }
    /// `k` es el nodo Array: sus hijos son el tamaño y el elemento.
    fn vector(&mut self, l: &mut Lector<'a>, k: usize) -> Res<Value> {
        let e = k + 2;
        if e >= self.fin(k) {
            return Err("vector sin elemento en la descripción".into());
        }
        let n = us(l.i32()?)?;
        if n > self.saldo && n > l.queda() {
            return Err(format!("cuenta imposible: {n}"));
        }
        if self.nodos[e].tipo == "UInt8" && !self.nodos[e].alinea {
            let b = l.bytes(n)?;
            return Ok(self.crudo(b));
        }
        (0..n).map(|_| self.valor(l, e)).collect::<Res<Vec<_>>>().map(Value::Array)
    }
}
/// JSON no tiene infinito ni NaN: van como texto.
fn decimal(t: &str) -> Value {
    t.parse().ok().and_then(serde_json::Number::from_f64).map_or_else(|| t.into(), Value::Number)
}
