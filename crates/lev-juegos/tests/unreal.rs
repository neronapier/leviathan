//! Unreal: paquetes con código de Blueprint, contenedores IoStore y el descompresor.
use lev_juegos::{Extraido, Informe, Memoria, Motor, detectar, extraer};
#[cfg(not(feature = "libre"))]
use lev_juegos::kraken;
#[path = "comun/ue.rs"]
mod ue;

/// Trozo comprimido de un juego real: un paquete de 3199 bytes (ver LICENCIAS.txt).
const GOLPE: &[u8] = include_bytes!("datos/tale_golpe.kraken");
const LARGO: usize = 3199;

fn abre(v: Vec<(&str, Vec<u8>)>) -> (Vec<Extraido>, Informe) {
    let mut s = vec![];
    let i = extraer(&Memoria::nueva(v.into_iter().map(|(n, d)| (n.to_string(), d))), &mut |x| s.push(x));
    (s, i)
}
fn texto(v: &[Extraido], r: &str) -> String {
    let x = v.iter().find(|x| x.ruta == r).unwrap_or_else(|| panic!("falta {r}: {:?}", v.iter().map(|x| &x.ruta).collect::<Vec<_>>()));
    String::from_utf8(x.datos.clone()).unwrap()
}
#[cfg(not(feature = "libre"))]
fn fnv(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, x| (h ^ *x as u64).wrapping_mul(0x100_0000_01b3))
}

#[test]
fn blueprint_con_bucle() {
    let (s, i) = abre(vec![("Content/Puerta.uasset", ue::blueprint())]);
    assert_eq!(i.notas, Vec::<String>::new());
    assert_eq!(texto(&s, "Content/Puerta.uasset.blueprint.txt"), "\
// Content/Puerta.uasset
class Puerta extends Actor {
    var veces: int;

    function Abrir(paso: int) {
        veces = 0;
        while (veces < 10) {
            veces = veces + 1;
        }
    }
}

");
    let d = &detectar(&Memoria::nueva([("x.uasset".to_string(), ue::blueprint())]))[0];
    assert_eq!((d.motor, &*d.version), (Motor::Unreal, "4"));
}
#[test]
fn cabecera_y_contenido_por_separado() {
    let b = ue::blueprint();
    let n = b.len() - 200;
    let (s, i) = abre(vec![("a.uasset", b[..n].to_vec()), ("a.uexp", b[n..].to_vec())]);
    assert_eq!(i.notas, Vec::<String>::new());
    assert!(texto(&s, "a.uasset.blueprint.txt").contains("while (veces < 10)"));
}
/// Una instrucción que no existe no se inventa ni se salta: se dice qué función falta y por qué.
#[test]
fn codigo_desconocido() {
    let mut b = ue::blueprint();
    let i = b.windows(2).rposition(|w| w == [0x0b, 0x53]).unwrap();
    b[i] = 0xfe;
    let (s, inf) = abre(vec![("a.uasset", b)]);
    assert!(texto(&s, "a.uasset.blueprint.txt").contains("La función Abrir no se pudo leer"));
    assert!(inf.notas.iter().any(|n| n.starts_with("1 de 1 funciones de Blueprint")), "{:?}", inf.notas);
}
#[cfg(not(feature = "libre"))]
#[test]
fn descomprime() {
    let b = kraken::abre(GOLPE, LARGO).unwrap();
    // La suma BLAKE3 del índice de ese juego se comprobó aparte; aquí basta una más simple de lo mismo.
    assert_eq!((b.len(), fnv(&b)), (LARGO, SUMA));
    assert!(kraken::abre(GOLPE, LARGO + 1).is_err());
    assert!(kraken::abre(&GOLPE[..700], LARGO).is_err());
}
#[cfg(not(feature = "libre"))]
const SUMA: u64 = 11400095669631378132;
#[cfg(not(feature = "libre"))]
#[test]
fn iostore() {
    let (t, c) = ue::iostore(&[(1, "Golpe.uasset", GOLPE, Some(LARGO)), (2, "datos.ubulk", b"tal cual", None)], 0);
    let (s, i) = abre(vec![("P/j.utoc", t.clone()), ("P/j.ucas", c.clone())]);
    assert_eq!(texto(&s, "P/j.utoc/datos.ubulk"), "tal cual");
    assert_eq!(texto(&s, "P/j.utoc/indice.csv"), "ruta,bytes\nGolpe.uasset,3199\ndatos.ubulk,8\n");
    assert!(i.notas.iter().any(|n| n.contains("falta global.utoc")), "{:?}", i.notas);
    // Los nombres del motor están en otro contenedor.
    let g = ue::guiones(&[
        ("/Script/CoreUObject", 0x61febf02cdde2af3, u64::MAX),
        ("Function", 0x574f27aec05072d0, 0x61febf02cdde2af3),
        ("/Script/Engine", 0x51acced3dc7c0922, u64::MAX),
        ("BlueprintGeneratedClass", 0x6b62d0815847a520, 0x51acced3dc7c0922),
    ]);
    let (gt, gc) = ue::iostore(&[(5, "", &g, None)], 0);
    let (s, i) = abre(vec![("P/j.utoc", t), ("P/j.ucas", c), ("P/global.utoc", gt), ("P/global.ucas", gc)]);
    let t = texto(&s, "P/j.utoc/Golpe.uasset.blueprint.txt");
    for x in ["class GC_EnemyGetHitTarget extends", "const pure event OnExecute(MyTarget: ", "if (K2Node_DynamicCast_bSuccess) {", "ReturnValue = CallFunc_OnExecute_ReturnValue;"] {
        assert!(t.contains(x), "{x}: {t}");
    }
    assert!(!i.notas.iter().any(|n| n.contains("no se pudieron leer") || n.contains("global")), "{:?}", i.notas);
}
/// Lo comprimido con Oodle se dice una vez por contenedor, y lo demás sale igual.
#[cfg(feature = "libre")]
#[test]
fn sin_oodle() {
    let (t, c) = ue::iostore(&[(1, "Golpe.uasset", GOLPE, Some(LARGO)), (2, "otro.ubulk", GOLPE, Some(LARGO)), (2, "datos.ubulk", b"tal cual", None)], 0);
    let (s, i) = abre(vec![("P/j.utoc", t), ("P/j.ucas", c)]);
    assert_eq!(texto(&s, "P/j.utoc/datos.ubulk"), "tal cual");
    assert_eq!(texto(&s, "P/j.utoc/indice.csv"), "ruta,bytes\nGolpe.uasset,3199\notro.ubulk,3199\ndatos.ubulk,8\n");
    let v: Vec<_> = i.notas.iter().filter(|n| n.contains("Oodle")).collect();
    assert_eq!(v, ["P/j.utoc: 2 archivos sin extraer: comprimido con Oodle, que la edición libre de Leviathan no abre (la normal sí)"]);
}
#[test]
fn iostore_cifrado() {
    let (t, c) = ue::iostore(&[(2, "a.bin", b"0123456789abcdef", None)], 2);
    let d = &detectar(&Memoria::nueva([("j.utoc".to_string(), t.clone())]))[0];
    assert_eq!((&*d.version, d.cifrado.len()), ("5", 1));
    let (s, i) = abre(vec![("j.utoc", t), ("j.ucas", c)]);
    assert!(s.is_empty());
    assert!(i.notas.iter().any(|n| n.contains("está cifrado: hace falta su clave")));
}
#[test]
fn rutas_hostiles() {
    let (t, c) = ue::iostore(&[(2, "../../../fuera.bin", b"x", None), (2, "C:\\fuera.bin", b"y", None), (2, "/etc/fuera", b"z", None)], 0);
    let (s, _) = abre(vec![("j.utoc", t), ("j.ucas", c)]);
    assert_eq!(s.len(), 4);
    for x in &s {
        assert!(x.ruta.starts_with("j.utoc/") && !x.ruta.contains(['\\', ':']) && x.ruta.split('/').all(|p| p != ".." && !p.is_empty()), "{}", x.ruta);
    }
}
#[test]
fn danados_sin_panico_ni_cuelgue() {
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = |t: usize| {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        (s % t.max(1) as u64) as usize
    };
    let raros = [0u8, 1, 0x7f, 0x80, 0xff];
    let mut machaca = |b: &mut Vec<u8>| {
        for _ in 0..1 + n(6) {
            let i = n(b.len());
            match n(4) {
                0 => b[i] = raros[n(5)],
                1 => b[i] ^= 1 << n(8),
                2 => b[i..].iter_mut().take(4).for_each(|x| *x = raros[4]),
                _ => b.truncate(i.max(1)),
            }
        }
    };
    #[cfg(not(feature = "libre"))]
    let zen = kraken::abre(GOLPE, LARGO).unwrap();
    #[cfg(feature = "libre")]
    let zen = ue::blueprint();
    let ini = std::time::Instant::now();
    for _ in 0..1500 {
        let mut b = ue::blueprint();
        machaca(&mut b);
        abre(vec![("a.uasset", b)]);
        let mut k = GOLPE.to_vec();
        machaca(&mut k);
        // Lo que devuelva mide lo pedido o es un error; no puede reservar más.
        #[cfg(not(feature = "libre"))]
        if let Ok(v) = kraken::abre(&k, LARGO) { assert_eq!(v.len(), LARGO) }
        let mut z = zen.clone();
        machaca(&mut z);
        let (mut t, mut c) = ue::iostore(&[(1, "Golpe.uasset", &z, None), (6, "cabecera", &z, None)], 0);
        if z.len() % 2 == 0 { machaca(&mut t) } else { machaca(&mut c) }
        abre(vec![("j.utoc", t), ("j.ucas", c)]);
    }
    assert!(ini.elapsed().as_secs() < 60, "{:?}", ini.elapsed());
}
