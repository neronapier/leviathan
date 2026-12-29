//! Un plugin averiado o malicioso solo puede fallar él: ni cuelga, ni agota la memoria, ni sale de su zona.
use lev_plugins::Plugin;
use std::path::Path;

const FICHA: &str = r#"{\"nombre\":\"p\",\"lenguaje\":\"L\",\"salida\":\"L\",\"formatos\":[\"F\"]}"#;
const LARGO: usize = 59;

fn modulo(extra: &str, reservar: &str, reconocer: &str, decompilar: &str) -> Vec<u8> {
    let t = format!(r#"(module {extra} (memory (export "memory") 2) (data (i32.const 16) "{FICHA}")
      (func (export "lev_interfaz") (result i32) i32.const 1)
      (func (export "lev_ficha") (result i64) i64.const {})
      (func (export "lev_reservar") (param i32) (result i32) {reservar})
      (func (export "lev_reconocer") (param i32 i32 i64) (result i32) {reconocer})
      (func (export "lev_decompilar") (param i32 i32) (result i64) {decompilar}))"#, (16u64 << 32) + LARGO as u64);
    wat::parse_str(t).unwrap()
}
fn cargar(b: &[u8]) -> Result<Plugin, String> {
    Plugin::de_bytes(b, Path::new("prueba.wasm"))
}
fn mal(b: &[u8]) -> String {
    cargar(b).err().expect("debía rechazarse")
}

#[test]
fn limites() {
    assert_eq!(FICHA.replace('\\', "").len(), LARGO);
    let (r, si, no) = ("i32.const 4096", "i32.const 1", "i64.const 0");
    let p = cargar(&modulo("", r, si, no)).unwrap();
    assert_eq!(p.reconocer(b"x"), Some(0));
    assert!(p.decompilar(b"x").unwrap_err().contains("respuesta no válida"));
    // Un formato que no existe no es ninguno.
    for k in ["0", "2", "-1", "2147483647"] {
        assert_eq!(cargar(&modulo("", r, &format!("i32.const {k}"), no)).unwrap().reconocer(b"x"), None);
    }
    // Bucle sin fin: se corta por trabajo.
    let p = cargar(&modulo("", r, "(loop br 0) i32.const 1", no)).unwrap();
    assert_eq!(p.reconocer(b"x"), None);
    // Direcciones fuera de su memoria, también las que desbordan.
    for z in ["-1", "131072", "2147483647"] {
        let p = cargar(&modulo("", &format!("i32.const {z}"), si, no)).unwrap();
        assert_eq!(p.reconocer(b"x"), None);
        assert!(p.decompilar(b"x").unwrap_err().contains("fuera de su memoria"));
    }
    for z in ["-1", "0x7fffffff00000010", "0x0001ffff00000010"] {
        assert!(cargar(&modulo("", r, si, &format!("i64.const {z}"))).unwrap().decompilar(b"x").is_err());
    }
    // Pide toda la memoria: no la obtiene.
    let p = cargar(&modulo("", r, "(i32.eq (memory.grow (i32.const 60000)) (i32.const -1))", no)).unwrap();
    assert_eq!(p.reconocer(b"x"), Some(0));
    // Recursión sin fin y trampa.
    let p = cargar(&modulo("(func $f call $f)", r, "call $f i32.const 1", "unreachable")).unwrap();
    assert_eq!(p.reconocer(b"x"), None);
    assert!(p.decompilar(b"x").is_err());
}

#[test]
fn rechazados() {
    assert!(mal(b"no es wasm").contains("no válido"));
    assert!(mal(&modulo(r#"(import "wasi_snapshot_preview1" "fd_write" (func (param i32)))"#, "i32.const 0", "i32.const 0", "i64.const 0")).contains("nada de fuera"));
    assert!(mal(&wat::parse_str("(module)").unwrap()).contains("memory"));
    assert!(mal(&wat::parse_str(r#"(module (memory (export "memory") 1) (func (export "lev_interfaz") (result i32) i32.const 9))"#).unwrap()).contains("versión 9"));
    // Se cuelga nada más arrancar.
    assert!(mal(&modulo("(func $s (loop br 0)) (start $s)", "i32.const 0", "i32.const 0", "i64.const 0")).contains("límite de trabajo"));
}
