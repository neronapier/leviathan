//! Compila los programas de prueba. Lo que no se pueda compilar en esta máquina se avisa y se salta.
#![allow(dead_code)]

use std::path::PathBuf;
use std::process::Command;

pub const PROGRAMA: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct punto { int x; double y; struct punto *sig; unsigned a : 3, b : 5; };
enum color { ROJO, VERDE = 7 };
typedef int (*operacion)(int, int);
__attribute__((noinline)) static int suma(int a, int b) { return a * 31 + b; }
__attribute__((noinline)) static int resta(int a, int b) { return a - b * 17; }
operacion tabla[2] = { suma, resta };
const char *mensaje = "hola desde la prueba";
__attribute__((noinline)) double area(struct punto *p, enum color c, const char *nombre) {
    if (!p) { printf("%s sin punto\n", nombre); return -1; }
    p->x += (int)strlen(nombre) + c; p->b = c; return p->x * p->y;
}
__attribute__((noinline)) int caso(int n) {
    switch (n) { case 0: return puts("cero"); case 1: return puts("uno"); case 2: return puts("dos"); case 3: return rand();
                 case 4: return puts("cuatro"); case 5: return puts("cinco") * 2; case 6: return n * 9; default: return -n; }
}
__attribute__((noinline)) void fallar(const char *m) { puts(m); exit(3); }
int main(int n, char **v) {
    struct punto p = { n, 2.5, 0, 0, 0 };
    if (n > 40) fallar(mensaje);
    printf("%d %f\n", tabla[n & 1](n, caso(n)), area(&p, VERDE, v[0]));
    return 0;
}
"#;

pub fn carpeta(nombre: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(nombre);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Cabeceras mínimas en `cab/` para destinos sin biblioteca de C instalada: se usan con `-nostdinc -Icab`.
pub fn cabeceras(prueba: &str) {
    let d = carpeta(prueba).join("cab");
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join("stdio.h"), "int printf(const char *, ...); int puts(const char *);").unwrap();
    std::fs::write(d.join("stdlib.h"), "int rand(void); void exit(int);").unwrap();
    std::fs::write(d.join("string.h"), "__SIZE_TYPE__ strlen(const char *); int _fltused;").unwrap();
}

/// Compila `PROGRAMA` y devuelve el resultado, o `None` si falta el compilador.
pub fn compilar(prueba: &str, nombre: &str, cc: &str, op: &[&str]) -> Option<Vec<u8>> {
    let d = carpeta(prueba);
    let fuente = d.join(format!("{nombre}.c"));
    std::fs::write(&fuente, PROGRAMA).unwrap();
    let sal = d.join(nombre);
    let r = Command::new(cc).current_dir(&d).arg(&fuente).arg("-o").arg(&sal).args(op).output();
    // MinGW añade la extensión si el nombre no tiene ninguna.
    let _ = std::fs::rename(sal.with_extension("exe"), &sal);
    match r {
        Ok(r) if r.status.success() => Some(std::fs::read(&sal).unwrap()),
        Ok(r) => {
            eprintln!("se salta {nombre}: {}", String::from_utf8_lossy(&r.stderr));
            None
        }
        Err(e) => {
            eprintln!("se salta {nombre}: {cc}: {e}");
            None
        }
    }
}
