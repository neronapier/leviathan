//! El proceso, por fuera y sin modelo: lo que hace falta para no colgar ni engañar a quien pregunta.
use std::io::Write;
use std::process::{Command, Stdio};

fn ia(args: &[&str], entrada: &[u8]) -> (i32, String, String) {
    let mut h = Command::new(env!("CARGO_BIN_EXE_leviathan-ia")).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let _ = h.stdin.take().unwrap().write_all(entrada);
    let r = h.wait_with_output().unwrap();
    (r.status.code().unwrap_or(-1), String::from_utf8_lossy(&r.stdout).into(), String::from_utf8_lossy(&r.stderr).into())
}

#[test]
fn un_archivo_que_no_es_un_modelo_se_dice() {
    let d = std::env::temp_dir().join(format!("lev-ia-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    let malos: [(&str, Vec<u8>); 4] = [("vacio", vec![]), ("texto", b"hola".to_vec()), ("cabecera", b"GGUF\x03\0\0\0\xff\xff\xff\xff\xff\xff\xff\x7f\xff\xff\xff\xff\xff\xff\xff\x7f".to_vec()), ("nada", b"GGUF\x03\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0".to_vec())];
    for (n, b) in malos {
        let r = d.join(n);
        std::fs::write(&r, b).unwrap();
        let (c, o, e) = ia(&["servir", "--cpu", "--modelo", r.to_str().unwrap()], b"");
        assert!(c != 0 && o.is_empty() && !e.is_empty(), "{n}: {c} {o} {e}");
    }
    let (c, _, e) = ia(&["servir", "--modelo", d.join("no-esta").to_str().unwrap()], b"");
    assert!(c == 1 && e.contains("no se puede abrir"), "{e}");
}

#[test]
fn los_modelos_que_ofrece_llevan_origen_licencia_y_suma() {
    let (c, o, _) = ia(&["modelos"], b"");
    let v: serde_json::Value = serde_json::from_str(&o).unwrap();
    assert_eq!(c, 0);
    for m in v.as_array().unwrap() {
        assert!(m["url"].as_str().unwrap().starts_with("https://huggingface.co/Qwen/") && m["licencia"] == "Apache-2.0");
        assert!(m["sha256"].as_str().unwrap().len() == 64 && m["bytes"].as_u64().unwrap() > 1 << 30);
    }
    assert_eq!(ia(&["descargar", "otro", "/no/existe"], b"").0, 1);
}
