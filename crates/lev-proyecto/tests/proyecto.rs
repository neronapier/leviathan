//! El proyecto reconstruido conserva todas las funciones, compila y se comporta igual que el texto de partida.
use lev_proyecto::{material::*, texto::*, *};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Azar(u64);
impl Azar {
    fn n(&mut self, m: u64) -> u64 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (self.0 >> 33) % m
    }
}

const PRELUDIO: &str = "#include <stdio.h>\n#include <string.h>\ntypedef struct { uint64_t a, b; } par64;\nstatic inline unsigned rotl32(unsigned x, unsigned n) { n &= 31; return n ? x << n | x >> (32 - n) : x; }\n";

/// Programa al estilo del núcleo: `mods` archivos imaginarios de `por` funciones, con variables compartidas,
/// tablas de punteros y trampas para el renombrado.
fn programa(sem: u64, mods: u64, por: u64) -> Unidad {
    let mut z = Azar(sem);
    let mut u = Unidad { nombre: "muestra.elf".into(), lenguaje: "c".into(), preludio: PRELUDIO.into(), ..Default::default() };
    u.importaciones = ["printf", "strlen", "__assert_fail", "puts"].iter().map(|n| Importacion { nombre: n.to_string(), biblioteca: "libc.so.6".into() }).collect();
    u.secciones = vec![
        Seccion { nombre: ".text".into(), dir: 0x1000, tam: 0x100_0000, clase: ClaseSeccion::Codigo },
        Seccion { nombre: ".rodata".into(), dir: 0x200_0000, tam: 0x100_0000, clase: ClaseSeccion::Constantes },
        Seccion { nombre: ".data".into(), dir: 0x400_0000, tam: 0x100_0000, clase: ClaseSeccion::Datos },
    ];
    let total = mods * por;
    let dir = |k: u64| 0x1000 + k * 64;
    let nom = |k: u64| format!("fun_{:x}", dir(k));
    for k in 0..total {
        let m = k / por;
        let v = 0x400_0000 + m * 64;
        let mut f = Funcion { dir: dir(k), tam: 60, nombre: nom(k), parametros: 1, devuelve: true, ..Default::default() };
        let mut t = format!("uint64_t {}(uint64_t p0)\n{{\n    uint64_t v1; /* {} en un comentario */\n\n    v1 = p0 * {} + dato_{v:x}[{}];\n", nom(k), nom(k / 2), k + 3, k % 4);
        f.datos.push(UsoDato { dir: v, uso: Uso::Lee, ancho: 8 });
        // Llamadas solo hacia atrás: el programa termina. Casi todas dentro de su módulo.
        for _ in 0..z.n(3) {
            let a = if z.n(5) > 0 { m * por } else { 0 };
            if a < k {
                let d = a + z.n(k - a);
                // Pocas llamadas por función para que el árbol no crezca sin medida.
                t += &format!("    if ((v1 & {}) == 1) {{\n        v1 ^= {}(v1 >> 3);\n    }}\n", 15 + 16 * z.n(2), nom(d));
                f.llamadas.push(Llamada { sitio: dir(k) + 5, a: Destino::Funcion(dir(d)), args: vec![Valor::Local { v: 0, desp: 0 }] });
            }
        }
        if k % 7 == 0 {
            let c = 0x200_0000 + k * 32;
            u.cadenas.push(Cadena { dir: c, texto: format!("{}: valor %lu // fun_1000\n", nom(k)) });
            t += &format!("    printf(\"{}: valor %lu // fun_1000\\n\", v1);\n", nom(k));
            f.cadenas.push(c);
            f.llamadas.push(Llamada { sitio: dir(k) + 9, a: Destino::Importacion(0), args: vec![Valor::Dato(c)] });
        }
        if k % 5 == 0 {
            // El nombre real quedó en una aserción; a veces choca con otro.
            let c = 0x210_0000 + k * 32;
            u.cadenas.push(Cadena { dir: c, texto: ["calcula_suma", "open", "v1", "dato_4000000", "p0"].get((k / 5) as usize).map_or(format!("paso_{k}"), |s| s.to_string()) });
            f.llamadas.push(Llamada { sitio: dir(k) + 12, a: Destino::Importacion(2), args: vec![Valor::Desconocido, Valor::Desconocido, Valor::Numero(k), Valor::Dato(c)] });
        }
        t += "    return v1;\n}\n";
        f.texto = t;
        u.funciones.push(f);
    }
    for m in 0..mods {
        let d = 0x400_0000 + m * 64;
        u.datos.push(Dato { dir: d, tam: 32, nombre: format!("dato_{d:x}"), definicion: format!("uint64_t dato_{d:x}[4] = {{{m}, 2, 3, 4}};"), ..Default::default() });
    }
    // Tabla de punteros que solo usa la función principal.
    let t = 0x480_0000;
    let filas: Vec<u64> = (0..6).map(|_| z.n(total)).collect();
    u.punteros = filas.iter().enumerate().map(|(k, f)| (t + 8 * k as u64, dir(*f))).collect();
    u.datos.push(Dato { dir: t, tam: 48, nombre: "tabla_4800000".into(), definicion: format!("uint64_t (*tabla_4800000[6])(uint64_t) = {{{}}};", filas.iter().map(|f| nom(*f)).collect::<Vec<_>>().join(", ")), declaracion: "uint64_t (*tabla_4800000[6])(uint64_t)".into(), ..Default::default() });
    let p = dir(total);
    let mut t = format!("int fun_{p:x}(int p0, uint64_t p1)\n{{\n    uint64_t v1;\n    int v2;\n\n    v1 = p0 + (p1 != 0);\n");
    let mut f = Funcion { dir: p, tam: 60, nombre: format!("fun_{p:x}"), parametros: 2, devuelve: true, ..Default::default() };
    for k in 0..total {
        t += &format!("    v1 += {}(v1 & 0xffff);\n", nom(k));
        f.llamadas.push(Llamada { sitio: p, a: Destino::Funcion(dir(k)), args: vec![] });
    }
    t += "    for (v2 = 0; v2 < 6; v2++) {\n        v1 ^= tabla_4800000[v2](v1);\n    }\n    printf(\"%lx\\n\", v1);\n    return (int)(v1 & 63);\n}\n";
    f.datos.push(UsoDato { dir: 0x480_0000, uso: Uso::Lee, ancho: 8 });
    f.texto = t;
    u.funciones.push(f);
    u.principal = Some(p);
    u
}

fn carpeta(n: &str) -> PathBuf {
    let base = std::env::var("LEV_TMP").map(PathBuf::from).unwrap_or_else(|_| std::env::temp_dir());
    let d = base.join(format!("lev-proyecto-{n}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}
fn corre(c: &mut Command) -> (Option<i32>, Vec<u8>) {
    let s = c.output().unwrap();
    assert!(s.stderr.is_empty() || s.status.success(), "{}", String::from_utf8_lossy(&s.stderr));
    (s.status.code(), s.stdout)
}
fn cmake(d: &Path) {
    let (a, _) = corre(Command::new("cmake").args(["-S", ".", "-B", "sale", "-DCMAKE_C_FLAGS=-w"]).current_dir(d));
    let (b, _) = corre(Command::new("cmake").args(["--build", "sale", "-j", "4"]).current_dir(d));
    assert_eq!((a, b), (Some(0), Some(0)), "{}", d.display());
}

#[test]
fn compila_y_se_comporta_igual() {
    for (sem, renombrar) in [(1, Some(Certeza::Propuesto)), (2, Some(Certeza::Deducido)), (3, None)] {
        let u = programa(sem, 6, 14);
        // Referencia: todo en un archivo, en orden de dirección y con sus nombres originales.
        let d = carpeta(&format!("igual{sem}"));
        let mut t = format!("#include <stdint.h>\n#include <stdbool.h>\n{PRELUDIO}");
        u.funciones.iter().for_each(|f| t += &format!("{};\n", prototipo(&f.texto, &f.nombre).unwrap()));
        u.datos.iter().for_each(|x| t += &format!("{}\n", x.definicion));
        u.funciones.iter().for_each(|f| t += &f.texto);
        t += &format!("int main(int c, char **v) {{ return fun_{:x}(c, (uint64_t)v); }}\n", u.principal.unwrap());
        std::fs::write(d.join("todo.c"), t).unwrap();
        corre(Command::new("gcc").args(["-w", "-O1", "-fwrapv", "todo.c", "-o", "todo"]).current_dir(&d));
        let m = Material { nombre: "muestra".into(), unidades: vec![u] };
        let p = reconstruir(&m, &Opciones { renombrar, archivos: true });
        assert_eq!(comprobar(&m, &p), Vec::<String>::new());
        assert!(!p.notas.iter().any(|n| n.contains("FALLIDA")), "{:?}", p.notas);
        assert!(p.modulos.len() > 1, "todo quedó en un módulo");
        assert_eq!(p.renombres.iter().any(|r| r.aplicado), renombrar.is_some());
        p.escribir(&m, &d.join("p")).unwrap();
        cmake(&d.join("p"));
        let (a, b) = (corre(&mut Command::new(d.join("todo"))), corre(&mut Command::new(d.join("p/sale/muestra"))));
        assert!(!a.1.is_empty());
        assert_eq!(a, b);
        std::fs::remove_dir_all(d).unwrap();
    }
}

#[test]
fn renombrar_respeta_todo_lo_demas() {
    let t = "int f(int f_) { /* f */ s.f = f(1) + p->f; puts(\"f\\\"f\"); // f\n#define f 3\n goto f; return 'f' + f; }\n";
    assert_eq!(renombrar(t, |n| (n == "f").then_some("nueva")), "int nueva(int f_) { /* f */ s.f = nueva(1) + p->f; puts(\"f\\\"f\"); // f\n#define f 3\n goto f; return 'f' + nueva; }\n");
    assert_eq!(renombrar("x = 0x1fULL + 1.5e+3f + R\"a(f \" )a\" f;", |n| (n == "f").then_some("g")), "x = 0x1fULL + 1.5e+3f + R\"a(f \" )a\" g;");
    assert_eq!(prototipo("static int\nf(int a, char *b[4])\n{ if (a) { return 1; } return 0; }", "f").unwrap(), "static int f(int a, char *b[4])");
    for mal in ["int f(void) { ", "int f(void) { } }", "int f(void) { } int g;", "int f(void);", "mov eax, 1", "", "int g(void) { }", "#define f\nint f(void) { }"] {
        assert_eq!(prototipo(mal, "f"), None, "{mal}");
    }
}

#[test]
fn nombre_nuevo_no_choca() {
    let u = programa(1, 6, 14);
    let todo: BTreeSet<String> = u.funciones.iter().flat_map(|f| piezas(&f.texto).into_iter().map(|p| f.texto[p.1].to_string()).collect::<Vec<_>>()).collect();
    let m = Material { nombre: "x".into(), unidades: vec![u] };
    let p = reconstruir(&m, &Opciones { renombrar: Some(Certeza::Propuesto), archivos: true });
    let n: Vec<&str> = p.renombres.iter().map(|r| r.ahora.as_str()).collect();
    assert_eq!(n.iter().collect::<BTreeSet<_>>().len(), n.len());
    assert!(n.iter().all(|n| !todo.contains(*n) && es_nombre(n) && !de_cabecera(n)), "{n:?}");
    // `open`, `v1` y `p0` son nombres verdaderos que aquí no se pueden usar tal cual.
    for x in ["calcula_suma", "open_2", "v1_2", "p0_2", "dato_4000000_2", "principal"] { assert!(n.contains(&x), "{x}: {n:?}") }
}

#[test]
fn nombres_repetidos_y_texto_incompleto() {
    let f = |dir, nombre: &str, texto: &str| Funcion { dir, tam: 8, nombre: nombre.into(), origen_nombre: OrigenNombre::Real, texto: texto.into(), ..Default::default() };
    let ll = |a| Llamada { sitio: 0, a: Destino::Funcion(a), args: vec![] };
    let mut u = Unidad { nombre: "rep".into(), lenguaje: "c".into(), ..Default::default() };
    u.funciones = vec![
        f(0x10, "prepara", "int prepara(void) { return 1; }"),
        f(0x20, "prepara", "int prepara(void) { return 2; }"),
        Funcion { llamadas: vec![ll(0x20)], ..f(0x30, "usa_b", "int usa_b(void) { return prepara(); }") },
        Funcion { llamadas: vec![ll(0x10), ll(0x20)], ..f(0x40, "usa_ambas", "int usa_ambas(void) { return prepara() + prepara(); }") },
        f(0x50, "rota", "int rota(void) { return */ 3; \\\n"),
        Funcion { estado: EstadoTexto::Parcial, ..f(0x60, "asm_60", "asm_60:\n  mov eax, 1 \\\n  ret") },
        Funcion { llamadas: vec![ll(0x60), ll(0x30), ll(0x10)], ..f(0x70, "main", "int main(void) { return usa_b() == 2 && prepara() == 1 ? 0 : asm_60(4); }") },
    ];
    let m = Material { nombre: "rep".into(), unidades: vec![u] };
    let p = reconstruir(&m, &Opciones::default());
    assert_eq!(comprobar(&m, &p), Vec::<String>::new());
    assert_eq!(p.sitios.iter().filter(|s| s.comentada).map(|s| s.de.dir).collect::<Vec<_>>(), [0x40, 0x50, 0x60]);
    let d = carpeta("rep");
    p.escribir(&m, &d).unwrap();
    cmake(&d);
    assert_eq!(corre(&mut Command::new(d.join("sale/rep"))).0, Some(0));
    std::fs::remove_dir_all(d).unwrap();
    // La comprobación detecta pérdidas, repeticiones y cambios.
    let mut q = p.clone();
    q.modulos[0].funciones.pop();
    q.sitios.remove(0);
    assert!(comprobar(&m, &q).len() >= 2);
    let mut q = p.clone();
    for a in &mut q.archivos { if let Contenido::Texto(t) = &mut a.contenido { *t = t.replace("return 2", "return 9") } }
    assert_eq!(comprobar(&m, &q).len(), 1);
}

#[test]
fn estructuras_y_clases() {
    use OrigenValor as O;
    let ac = |v, desp, ancho, escribe| Acceso { v, desp, ancho, escribe, ..Default::default() };
    let base = |dir, valores, accesos| Funcion { dir, tam: 200, nombre: format!("fun_{dir:x}"), parametros: 1, valores, accesos, ..Default::default() };
    let mut u = Unidad { nombre: "t".into(), lenguaje: "c++".into(), ..Default::default() };
    // crea(): p = malloc(24); p->0 = tabla; inicia(p)
    u.importaciones = vec![Importacion { nombre: "malloc".into(), ..Default::default() }];
    u.funciones = vec![
        Funcion { parametros: 0, llamadas: vec![Llamada { sitio: 0x101, a: Destino::Importacion(0), args: vec![Valor::Numero(24)] }, Llamada { sitio: 0x102, a: Destino::Funcion(0x200), args: vec![Valor::Local { v: 0, desp: 0 }] }], ..base(0x100, vec![O::Retorno(0)], vec![Acceso { guarda: Valor::Dato(0x1010), ..ac(0, 0, 8, true) }]) },
        base(0x200, vec![O::Parametro(0)], vec![ac(0, 8, 4, false), Acceso { naturaleza: Naturaleza::Flotante, ..ac(0, 16, 8, true) }]),
        base(0x300, vec![O::Parametro(0)], vec![Acceso { naturaleza: Naturaleza::ConSigno, ..ac(0, 12, 4, false) }]),
        base(0x400, vec![O::Parametro(0)], vec![ac(0, 3, 1, false), ac(0, 8, 8, false)]),
    ];
    u.cadenas = vec![Cadena { dir: 0x3000, texto: "N5banco6CuentaE".into() }];
    // Tabla en 0x1010 (información en -8) con un método; información con su nombre en +8.
    u.punteros = vec![(0x1008, 0x2000), (0x1010, 0x300), (0x2008, 0x3000)];
    let p = reconstruir(&Material { nombre: "t".into(), unidades: vec![u] }, &Opciones::default());
    let t = p.tipos.iter().find(|t| t.nombre == "banco_Cuenta").expect("clase con nombre de RTTI");
    assert_eq!(t.campos.iter().map(|c| (c.desp, c.ancho)).collect::<Vec<_>>(), [(0, 8), (8, 4), (12, 4), (16, 8)]);
    assert_eq!((t.tam_reservado, t.certeza, &t.metodos[..]), (Some(24), Certeza::Hecho, &[0x300][..]));
    assert!(matches!(t.campos[3].tipo, TipoCampo::Flotante) && t.campos[2].tipo == TipoCampo::Entero { con_signo: Some(true) });
    // Los accesos de 0x400 contradicen a los demás: es otro tipo.
    assert!(!t.usos.iter().any(|x| x.0.dir == 0x400));
    let h = p.texto("include/tipos.h").unwrap();
    let d = carpeta("tipos");
    std::fs::write(d.join("t.c"), h).unwrap();
    corre(Command::new("gcc").args(["-Wall", "-Werror", "-c", "t.c"]).current_dir(&d));
    std::fs::remove_dir_all(d).unwrap();
}

#[test]
fn gestionados_y_rutas_hostiles() {
    let a = |r: &str, t: &str| ArchivoFuente { ruta: r.into(), texto: t.into() };
    let java = Unidad { nombre: "tienda.jar".into(), lenguaje: "java".into(), archivos: vec![
        a("ventas/Caja.java", "package ventas; class Caja { /* Pedido */ Cliente c; }"),
        a("ventas/Cliente.java", "package ventas; class Cliente { String s = \"Caja\"; }"),
        a("ventas/Inicio.java", "package ventas; class Inicio { public static void main(String[] a) { new Caja(); } }"),
        a("../../etc/passwd", "x"), a("C:\\con\\a.java", "x"), a("ventas/caja.java", "x"), a("ventas", "x"), a("", "x"),
    ], recursos: vec![Recurso { ruta: "img/../../logo.png".into(), bytes: vec![1, 2] }], ..Default::default() };
    let py = Unidad { nombre: "app".into(), lenguaje: "python".into(), archivos: vec![a("app/__init__.py", ""), a("app/uno.py", "from . import dos\nimport os\n"), a("app/dos.py", "from app.uno import x\n")], ..Default::default() };
    let m = Material { nombre: "todo".into(), unidades: vec![java, py] };
    let p = reconstruir(&m, &Opciones::default());
    assert_eq!(p.relaciones.archivos, [(0, 0, 1), (0, 2, 0), (1, 1, 0), (1, 1, 2), (1, 2, 1)]);
    let r: BTreeSet<String> = p.archivos.iter().map(|a| a.ruta.to_lowercase()).collect();
    assert_eq!(r.len(), p.archivos.len());
    for a in &r { assert!(!a.starts_with('/') && !a.contains('\\') && !a.contains(':') && a.split('/').all(|p| !p.is_empty() && p != ".." && p != "."), "{a}") }
    for a in ["tienda/pom.xml", "tienda/src/main/java/ventas/caja.java", "app/pyproject.toml", "tienda/recursos/img/logo.png"] { assert!(r.contains(a), "{a}: {r:?}") }
    let d = carpeta("rutas");
    p.escribir(&m, &d).unwrap();
    std::fs::remove_dir_all(d).unwrap();
}

/// Material sin sentido: índices fuera de rango, ciclos, valores extremos. No debe fallar ni perder funciones.
#[test]
fn entradas_hostiles() {
    let mut z = Azar(77);
    let raros = [0, 1, 7, 8, 0x1000, 0x1008, 0x2000, u64::MAX, u64::MAX - 7, 1 << 63, i64::MAX as u64];
    for _ in 0..std::env::var("LEV_CASOS").map_or(400, |n| n.parse().unwrap()) {
        let mut u = Unidad { nombre: ["", "..", "a/b", "libx.so"][z.n(4) as usize].into(), lenguaje: ["c", "", "java", "python", "Ñ"][z.n(5) as usize].into(), ..Default::default() };
        let d = |z: &mut Azar| if z.n(3) == 0 { raros[z.n(raros.len() as u64) as usize] } else { 0x1000 + z.n(40) * 8 };
        let val = |z: &mut Azar| match z.n(5) { 0 => Valor::Desconocido, 1 => Valor::Numero(d(z)), 2 => Valor::Dato(d(z)), 3 => Valor::Funcion(d(z)), _ => Valor::Local { v: z.n(6) as u32, desp: d(z) as i64 } };
        let txt = ["int fun(void) { return 1; }", "\"", "/*", "}{", "'\\", "R\"(", "#", "\u{fe0f}ñ", "int x(){}\\", "a.b->c...", "0x1e+", "'"];
        for k in 0..z.n(30) {
            let mut f = Funcion { dir: d(&mut z), tam: d(&mut z), nombre: ["fun", "", "ñ", "main", "int", "a b"].get(z.n(7) as usize).map_or(format!("f{k}"), |s| s.to_string()), parametros: z.n(5) as u16, texto: txt[z.n(txt.len() as u64) as usize].into(), ..Default::default() };
            if z.n(2) == 0 { f.texto = format!("int {}(int a) {{ return fun(a) + f3(1); }}", f.nombre) }
            f.valores = (0..z.n(6)).map(|_| match z.n(8) { 0 => OrigenValor::Desconocido, 1 => OrigenValor::Parametro(z.n(9) as u16), 2 => OrigenValor::Retorno(z.n(9) as u32), 3 => OrigenValor::Carga { v: z.n(9) as u32, desp: d(&mut z) as i64 }, 4 => OrigenValor::CargaGlobal(d(&mut z)), 5 => OrigenValor::DirGlobal(d(&mut z)), 6 => OrigenValor::Pila(d(&mut z) as i64), _ => OrigenValor::Mezcla(vec![val(&mut z), val(&mut z)]) }).collect();
            f.accesos = (0..z.n(8)).map(|_| Acceso { v: z.n(7) as u32, desp: d(&mut z) as i64, ancho: [0, 1, 2, 4, 8, 16, 3, 255][z.n(8) as usize], escribe: z.n(2) == 0, escala: (z.n(3) == 0).then_some(z.n(99) as u32), guarda: val(&mut z), ..Default::default() }).collect();
            f.llamadas = (0..z.n(5)).map(|_| Llamada { sitio: d(&mut z), a: match z.n(3) { 0 => Destino::Indirecta, 1 => Destino::Importacion(z.n(4) as u32), _ => Destino::Funcion(d(&mut z)) }, args: (0..z.n(5)).map(|_| val(&mut z)).collect() }).collect();
            f.datos = (0..z.n(4)).map(|_| UsoDato { dir: d(&mut z), ..Default::default() }).collect();
            f.cadenas = (0..z.n(4)).map(|_| d(&mut z)).collect();
            f.retornos = vec![val(&mut z)];
            f.casos = vec![Casos { v: z.n(9) as u32, desp: d(&mut z) as i64, constantes: vec![1, 2, d(&mut z)] }];
            f.fuente = (z.n(4) == 0).then(|| ["", "/", "a.c", "../../x.c"][z.n(4) as usize].into());
            f.biblioteca = (z.n(5) == 0).then(|| "../lib x".into());
            u.funciones.push(f);
        }
        u.punteros = (0..z.n(20)).map(|_| (d(&mut z), d(&mut z))).collect();
        u.cadenas = (0..z.n(20)).map(|_| Cadena { dir: d(&mut z), texto: ["", "N", "N9999999999999999999x", "x.c", "a_b: x", "*/", "4Caja"][z.n(7) as usize].into() }).collect();
        u.secciones = (0..z.n(4)).map(|_| Seccion { nombre: String::new(), dir: d(&mut z), tam: d(&mut z), clase: ClaseSeccion::Datos }).collect();
        u.importaciones = vec![Importacion { nombre: "__assert_fail".into(), biblioteca: "lib;x.so".into() }, Importacion { nombre: "malloc".into(), ..Default::default() }];
        u.exportaciones = vec![Exportacion { nombre: "malloc".into(), dir: d(&mut z) }];
        (u.entrada, u.principal) = (Some(d(&mut z)), Some(d(&mut z)));
        let m = Material { nombre: "h".into(), unidades: vec![u.clone(), u] };
        let p = reconstruir(&m, &Opciones { renombrar: Some(Certeza::Propuesto), archivos: true });
        assert_eq!(comprobar(&m, &p), Vec::<String>::new());
    }
}

#[test]
fn determinista_y_rapido() {
    let u = programa(9, if cfg!(debug_assertions) { 100 } else { 2500 }, 20);
    let n = u.funciones.len();
    let m = Material { nombre: "g".into(), unidades: vec![u] };
    let con = |h| rayon::ThreadPoolBuilder::new().num_threads(h).build().unwrap().install(|| {
        let t = std::time::Instant::now();
        let p = reconstruir(&m, &Opciones::default());
        eprintln!("{n} funciones con {h} hilos: {:.2?}, {} módulos, {} archivos", t.elapsed(), p.modulos.len(), p.archivos.len());
        p
    });
    let (a, b) = (con(1), con(8));
    assert!(a.archivos == b.archivos, "la salida depende del número de hilos");
    assert!(serde_json::to_vec(&a).unwrap() == serde_json::to_vec(&b).unwrap());
    // El material viaja entero por serde.
    let ida = serde_json::to_string(&m.unidades[0].funciones[7]).unwrap();
    assert_eq!(ida, serde_json::to_string(&serde_json::from_str::<Funcion>(&ida).unwrap()).unwrap());
}
