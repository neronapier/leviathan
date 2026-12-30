//! Injertos: cada función recuperada, compilada, sustituye a la original dentro de su propio programa, que se ejecuta con
//! datos de verdad. Si la salida cambia, el C no hace lo mismo. No interviene nada del verificador: gcc compila y el
//! procesador ejecuta. Solo se ejecutan programas compilados aquí o indicados por quien prueba.
//! `medida` lo hace con los programas de LEV_INJERTOS, un archivo con líneas «binario<tab>orden<tab>lista»: la orden es de
//! sh, con $P el programa; la lista, opcional, un archivo con los nombres de sus funciones. Se enlazan sin PIE y con
//! `injertos/injerto.c`; también valen los de 32 bits. Los de ARM64, estáticos,
//! van en un emulador: la orden son sus argumentos y, con « ; », los de cada una de varias ejecuciones seguidas. LEV_INJERTOS_SALE: carpeta donde quedan el C y un registro. LEV_SOLO=función,función.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[path = "injertos/emula.rs"]
mod emula;
use leviathan::{modelo::Programa, nativo, verificar::{Informe, Nivel, Opciones}};
use object::{Object, ObjectSection, ObjectSymbol, SymbolKind};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const BASE: u64 = 0x2000_0000;
const BASE_ARM: u64 = 0x400_0000;

pub struct Injertos {
    pub p: Programa,
    pub informes: Vec<Informe>,
    /// Función -> dirección de la suya en `imagen`.
    pub nuevas: BTreeMap<u64, u64>,
    pub imagen: PathBuf,
    /// Las que no compilan, con su motivo.
    pub no_compila: Vec<(String, String)>,
}

/// Decompila el programa y deja compiladas, en una imagen, las funciones que tienen C.
/// `mias`: las del programa; sin ellas, todas (un programa estático lleva dentro la biblioteca de C).
pub fn preparar(bin: &Path, d: &Path, mias: &[String]) -> Injertos {
    let b = std::fs::read(bin).unwrap();
    let nombre = bin.file_name().unwrap().to_string_lossy().into_owned();
    let (p, informes, _) = nativo::decompilar(&b, &nombre, &Opciones::default(), &Default::default()).unwrap();
    let o = object::File::parse(&*b).unwrap();
    let arm = o.architecture() == object::Architecture::Aarch64;
    let m32 = o.architecture() == object::Architecture::I386;
    let compilador = |e: &[&str], de: &Path, a: &Path, define: Option<String>| {
        let mut c = Command::new("timeout");
        // Con miles de saltos calculados gcc puede tardar horas.
        c.args(["-k", "1", "240", if arm { "clang" } else { "gcc" }]);
        // Sin biblioteca, `main` es una función más y clang no le exige sus parámetros.
        if arm { c.args(["--target=aarch64-linux-gnu", "-ffreestanding"]); }
        if m32 { c.arg("-m32"); }
        c.env("LC_ALL", "C").args(["-std=gnu17", "-w", "-O1", "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks", "-ffp-contract=off", "-fno-pic", "-fno-pie", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-c"]).args(e);
        if let Some(x) = define { c.arg(x); }
        let s = c.arg("-o").arg(a).arg(de).output().unwrap();
        if s.status.success() { Ok(()) } else { Err(String::from_utf8_lossy(&s.stderr).lines().find(|l| l.contains("error")).unwrap_or("?").to_string()) }
    };
    std::fs::write(d.join("comun.h"), &p.cabecera).unwrap();
    let inc = format!("-I{}", d.display());
    // Las del arranque y las de este arnés no son del programa.
    let ajenas = ["_start", "_init", "_fini", "injerta", "deregister_tm_clones", "register_tm_clones", "__do_global_dtors_aux", "frame_dummy", "_dl_relocate_static_pie"];
    let propias: BTreeSet<u64> = o.symbols().filter(|s| s.kind() == SymbolKind::Text && s.is_definition()).map(|s| s.address()).collect();
    let r: Vec<(u64, String, Result<PathBuf, String>)> = p.funciones.par_iter().filter(|f| !ajenas.contains(&&f.nombre[..]) && propias.contains(&f.dir) && (mias.is_empty() || mias.contains(&f.nombre))).filter_map(|f| {
        let c = f.c.as_ref()?;
        let (fc, fo) = (d.join(format!("{}.c", f.id)), d.join(format!("{}.o", f.id)));
        std::fs::write(&fc, format!("#include \"comun.h\"\n{c}\n")).unwrap();
        Some((f.dir, f.id.clone(), compilador(&[&inc], &fc, &fo, Some(format!("-D{0}=inj_{0}", f.id))).map(|_| fo)))
    }).collect();
    let mut no_compila = vec![];
    let mut objetos = vec![];
    for (_, n, x) in r { match x { Ok(o) => objetos.push(o), Err(e) => no_compila.push((n, e)) } }
    // Todo lo demás conserva la dirección que tiene en el programa.
    let mut defs: BTreeMap<String, u64> = o.symbols().chain(o.dynamic_symbols()).filter(|s| s.is_definition() && s.address() != 0)
        // El símbolo de una función que se elige al cargar es el de quien la elige.
        .filter(|s| !matches!(s.flags(), object::SymbolFlags::Elf { st_info, .. } if st_info.0 & 15 == 10)).filter_map(|s| Some((s.name().ok()?.split('@').next()?.to_string(), s.address()))).collect();
    defs.extend(p.globales.iter().map(|g| (g.nombre.clone(), g.dir)));
    // También los bloques de datos enteros, que empiezan alineados a 64.
    defs.extend(p.unidad.iter().flat_map(|u| &u.datos).filter(|x| x.nombre != "datos_hilo").map(|x| (x.nombre.clone(), if x.definicion.is_empty() { x.dir } else { x.dir & !63 })));
    defs.extend(p.funciones.iter().map(|f| (f.id.clone(), f.dir)));
    defs.remove("_GLOBAL_OFFSET_TABLE_");
    let ejecutable = |d: u64| p.bloques.iter().any(|b| b.x && d >= b.inicio && d - b.inicio < b.tam);
    let mut asm = String::from(".text\n");
    let mut pasos = BTreeSet::new();
    for e in &p.externas {
        if ejecutable(e.dir) { defs.insert(e.nombre.clone(), e.dir); } else if e.dir != 0 && !defs.contains_key(&e.nombre) {
            asm += &if arm { format!(".globl {0}\n{0}: adrp x16, {1:#x}\n ldr x16, [x16, #{2}]\n br x16\n", e.nombre, e.dir & !4095, e.dir & 4095) } else { format!(".globl {0}\n{0}: jmp *{1:#x}\n", e.nombre, e.dir) };
        }
    }
    // La única ayuda que el C pide a la biblioteca de matemáticas aunque el programa no la use.
    if m32 { asm += ".weak fmodl\nfmodl: fldt 16(%esp)\n fldt 4(%esp)\n1: fprem\n fnstsw %ax\n test $4, %ah\n jnz 1b\n fstp %st(1)\n ret\n"; } else if !arm { asm += ".weak fmodl\nfmodl: fldt 24(%rsp)\n fldt 8(%rsp)\n1: fprem\n fnstsw %ax\n test $4, %ah\n jnz 1b\n fstp %st(1)\n ret\n"; }
    // En 32 bits el C recibe todo en la pila. Entre él y las que usan registros, o retiran sus argumentos, va un paso que
    // copia de más lo que haya en la pila: no se sabe cuánto es suyo.
    for f in p.funciones.iter().filter(|f| m32 && !ajenas.contains(&&f.nombre[..])) {
        let c = f.c.as_deref().unwrap_or_default();
        let regs: Vec<&str> = c.lines().find_map(|l| l.strip_prefix("/* Recibe ")).map_or(vec![], |l| l.trim_end_matches(". */").split(", ").map(|x| x.rsplit(' ').next().unwrap()).collect());
        let limpia: usize = c.lines().find_map(|l| l.strip_prefix("/* Retira ")).map_or(0, |l| l.split(' ').next().unwrap().parse().unwrap());
        if regs.is_empty() && limpia == 0 { continue }
        let (id, n) = (&f.id, regs.len());
        // La pila tiene que quedar alineada a 16 en cada llamada.
        let alinea = |k: usize| format!(" andl $-16, %esp\n subl ${}, %esp\n", (16 - 4 * k % 16) % 16);
        let copia = |desde: usize| (0..16).rev().map(|k| format!(" pushl {}(%ebp)\n", 8 + 4 * (desde + k))).collect::<String>();
        asm += &format!(".globl entra_{id}\nentra_{id}: pushl %ebp\n movl %esp, %ebp\n{}{}{} call inj_{id}\n leave\n ret ${limpia}\n", alinea(16 + n), copia(0), regs.iter().rev().map(|r| format!(" pushl %{r}\n")).collect::<String>());
        let carga: String = regs.iter().enumerate().map(|(k, r)| format!(" movl {}(%ebp), %{r}\n", 8 + 4 * k)).collect();
        asm += &format!(".globl {id}\n{id}: pushl %ebp\n movl %esp, %ebp\n{}{}{carga} call original_{id}\n leave\n ret\n", alinea(16), copia(n));
        defs.remove(id);
        defs.insert(format!("original_{id}"), f.dir);
        pasos.insert(f.dir);
    }
    asm += ".section .note.GNU-stack,\"\",@progbits\n";
    std::fs::write(d.join("saltos.s"), asm).unwrap();
    compilador(&[], &d.join("saltos.s"), &d.join("saltos.o"), None).unwrap();
    std::fs::write(d.join("defs.ld"), defs.iter().filter(|x| x.0.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')).map(|(n, d)| format!("{n} = {d:#x};\n")).collect::<String>()).unwrap();
    std::fs::write(d.join("objetos"), objetos.iter().map(|o| format!("\"{}\"\n", o.display())).collect::<String>()).unwrap();
    let elf = d.join("injertos.elf");
    let base = if arm { BASE_ARM } else { BASE };
    let mut enlaza = Command::new(if arm { "ld.lld" } else { "ld" });
    let s = enlaza.env("LC_ALL", "C").args(if arm { &[][..] } else if m32 { &["--no-warn-rwx-segments", "-m", "elf_i386"][..] } else { &["--no-warn-rwx-segments"][..] }).args(["-z", "noexecstack", "-N", "-e", "0", "--unresolved-symbols=report-all", "--noinhibit-exec"]).arg(format!("-Ttext={base:#x}")).arg("-o").arg(&elf).arg(d.join("saltos.o")).arg(format!("@{}", d.join("objetos").display())).arg(d.join("defs.ld")).output().unwrap();
    let faltan: BTreeSet<String> = String::from_utf8_lossy(&s.stderr).lines().filter(|l| l.contains("undefined")).map(|l| l.rsplit(['`', ' ']).next().unwrap().trim_matches(['\'', '`']).to_string()).collect();
    if !faltan.is_empty() { println!("    sin definir: {faltan:?}") }
    let e = std::fs::read(&elf).unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&s.stderr)));
    let e = object::File::parse(&*e).unwrap();
    let mut im = vec![];
    for s in e.sections().filter(|s| s.address() >= base) {
        let k = (s.address() - base) as usize;
        let v = s.data().unwrap_or(&[]);
        im.resize(im.len().max(k + s.size() as usize), 0);
        im[k..k + v.len()].copy_from_slice(v);
    }
    let imagen = d.join("imagen");
    std::fs::write(&imagen, im).unwrap();
    let dirs: BTreeMap<&str, u64> = p.funciones.iter().map(|f| (&f.id[..], f.dir)).collect();
    // El salto que las desvía ocupa 5 bytes en x86: en una más corta pisaría la siguiente.
    let cabe = |d: u64| arm || propias.range(d + 1..).next().is_none_or(|x| x - d >= 5);
    let nuevas = e.symbols().filter_map(|s| {
        let n = s.name().ok()?;
        let d = *dirs.get(n.strip_prefix("inj_").or(n.strip_prefix("entra_"))?)?;
        (pasos.contains(&d) == n.starts_with("entra_")).then_some((d, s.address()))
    }).filter(|x: &(u64, u64)| cabe(x.0)).collect();
    Injertos { p, informes, nuevas, imagen, no_compila }
}

/// Ejecuta la orden con esas funciones cambiadas. El tope es de tiempo de procesador, para que no dependa de la carga. Devuelve lo que se ve desde fuera y cuántas veces se entró en ellas.
fn correr(bin: &Path, orden: &str, d: &Path, i: Option<(&Injertos, &[u64])>, tope: f32) -> ((Option<i32>, Vec<u8>), u64) {
    let t = tempfile::tempdir_in(d).unwrap();
    let b = std::fs::read(bin).unwrap();
    if b[18] == 183 {
        let im = i.map(|(i, _)| std::fs::read(&i.imagen).unwrap());
        let c: Vec<(u64, u64)> = i.iter().flat_map(|(i, fs)| fs.iter().map(|f| (*f, i.nuevas[f]))).collect();
        let (mut todo, mut n) = ((Some(0), vec![]), 0);
        for x in orden.split(" ; ") {
            let args: Vec<String> = std::iter::once("programa").chain(x.split_whitespace()).map(str::to_string).collect();
            let (s, k) = emula::ejecutar(&b, &args, t.path(), im.as_deref().map(|v| (BASE_ARM, v)), &c, (tope * 1e7) as u64);
            todo.1.extend(s.1);
            todo.1.extend(format!("\n[{:?}]\n", s.0).bytes());
            todo.0 = s.0;
            n += k;
        }
        return (todo, n);
    }
    let cuenta = t.path().join("cuenta");
    std::fs::write(&cuenta, [0; 4096]).unwrap();
    let mut c = Command::new("setarch");
    c.args(["-R", "timeout", "-k", "1", "300", "sh", "-c", &format!("ulimit -t {}; {orden}", tope.ceil())]).current_dir(t.path()).env("P", bin).stdin(Stdio::null()).stderr(Stdio::null());
    if let Some((i, fs)) = i {
        c.env("LEV_INJ", &i.imagen).env("LEV_INJ_C", &cuenta).env("LEV_INJ_F", fs.iter().map(|f| format!("{f:x}:{:x}", i.nuevas[f])).collect::<Vec<_>>().join(","));
    }
    let s = c.output().unwrap();
    let n = u64::from_le_bytes(std::fs::read(&cuenta).unwrap()[..8].try_into().unwrap());
    ((s.status.code(), s.stdout), n)
}

/// Lo que se sabe de una función injertada.
pub struct Fila { pub nombre: String, pub informe: Informe, pub veces: u64, pub igual: bool, pub ve: String }

pub fn medir(bin: &Path, orden: &str, d: &Path, mias: &[String]) -> (Vec<Fila>, Injertos) {
    let i = preparar(bin, d, mias);
    let ini = std::time::Instant::now();
    let (base, _) = correr(bin, orden, d, None, 60.0);
    let tope = (ini.elapsed().as_secs_f32() * 10.0).clamp(10.0, 60.0);
    for _ in 0..2 { assert!(correr(bin, orden, d, None, 60.0).0 == base, "{}: la orden no da siempre lo mismo", bin.display()) }
    let filas = i.nuevas.keys().collect::<Vec<_>>().par_iter().map(|&&f| {
        let k = i.p.funciones.iter().position(|x| x.dir == f).unwrap();
        let (s, veces) = correr(bin, orden, d, Some((&i, &[f])), tope);
        let igual = s == base;
        let ve = if igual { String::new() } else {
            let (a, b): (Vec<_>, Vec<_>) = (String::from_utf8_lossy(&base.1).lines().map(str::to_string).collect(), String::from_utf8_lossy(&s.1).lines().map(str::to_string).collect());
            let q = a.iter().zip(&b).take_while(|x| x.0 == x.1).count();
            format!("código {:?} y era {:?}; línea {}: {:?} y era {:?}", s.0, base.0, q + 1, b.get(q).map(|x| x.chars().take(80).collect::<String>()), a.get(q).map(|x| x.chars().take(80).collect::<String>()))
        };
        Fila { nombre: i.p.funciones[k].id.clone(), informe: i.informes[k].clone(), veces, igual, ve }
    }).collect();
    (filas, i)
}

/// Lo que avisa de que una función puede no hacer lo mismo, aparte de que falte evidencia.
fn avisa(i: &Informe) -> bool {
    i.diverge || i.limitaciones.iter().any(|l| !["las entradas ", "solo ", "no se ha visto "].iter().any(|x| l.starts_with(x)) && !l.contains("comparaciones sin probar"))
}

/// Compila sin PIE un programa de `tests/injertos` con el arnés dentro.
fn compila(d: &Path, fuente: &str, con: &str, op: &str) -> PathBuf {
    let de = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/injertos");
    let bin = d.join(format!("{fuente}.{con}{op}"));
    let mut c = Command::new(con);
    // Lo que gcc sabe de los registros que toca una función no vale cuando se cambia por otra.
    if con == "gcc" { c.arg("-fno-ipa-ra"); }
    let s = c.args([op, "-w", "-no-pie", "-fno-pie", "-fwrapv", "-o"]).arg(&bin).arg(de.join(format!("{fuente}.c"))).arg(de.join("injerto.c")).arg("-lm").output().unwrap();
    assert!(s.status.success(), "{}", String::from_utf8_lossy(&s.stderr));
    bin
}
/// Todas las funciones compilan y dentro del programa hacen lo mismo que la original.
fn todas_iguales(bin: &Path, orden: &str, d: &Path, mias: &[String], minimo: usize) {
    let (fs, i) = medir(bin, orden, d, mias);
    assert!(i.no_compila.is_empty(), "{}: {:?}", bin.display(), i.no_compila);
    let mal: Vec<_> = fs.iter().filter(|f| !f.igual).map(|f| format!("{} ({:?}): {}", f.nombre, f.informe.nivel, f.ve)).collect();
    assert!(mal.is_empty(), "{}: {mal:#?}", bin.display());
    let mal: Vec<_> = fs.iter().filter(|f| f.informe.diverge).map(|f| format!("{}: {:?}", f.nombre, f.informe.contraejemplo)).collect();
    assert!(mal.is_empty(), "{}: el verificador las da por incorrectas: {mal:#?}", bin.display());
    let usadas = fs.iter().filter(|f| f.veces > 0).count();
    assert!(usadas >= minimo, "{}: solo se ejecutan {usadas}", bin.display());
}
/// `switch` densos, dispersos, anidados, con rangos, con tablas de 8 y 64 bits y saltos calculados.
#[test]
fn los_saltos_hacen_lo_mismo_que_el_original() { con_todos("saltos", 25) }
fn con_todos(fuente: &str, minimo: usize) {
    for con in ["gcc", "clang"] {
        for op in ["-O0", "-O2", "-O3"] {
            let d = tempfile::tempdir().unwrap();
            todas_iguales(&compila(d.path(), fuente, con, op), "$P", d.path(), &[], minimo);
        }
    }
}
/// Un argumento variable que ya estaba en su registro al entrar no se pierde, y el formato dice cuántos son.
#[test]
fn los_argumentos_variables_llegan_todos() { con_todos("variables", 9) }
/// Una estructura por valor va en la pila aunque queden registros libres.
#[test]
fn las_estructuras_por_valor_se_recogen_de_la_pila() { con_todos("valor", 5) }
/// El resultado de `bsr` cuenta como un valor aunque con 0 no esté definido.
#[test]
fn la_cuenta_de_ceros_se_devuelve() { con_todos("ceros", 4) }
/// Un real pasa por varias funciones sin volverse entero, y un campo que es puntero o real se lee por sus bits.
#[test]
fn los_reales_que_solo_se_pasan_siguen_siendo_reales() { con_todos("reales", 7) }
/// Un puntero a un texto se compara con ese objeto, no con otra copia; y un real que pasa por el registro de los enteros se devuelve.
#[test]
fn los_textos_que_se_comparan_son_el_mismo_objeto() { con_todos("nombres", 12) }
/// De una función a la que solo se llega por un puntero nadie dice si devuelve algo: lo dice su código.
#[test]
fn las_que_se_llaman_por_un_puntero_devuelven_lo_suyo() { con_todos("punteros", 5) }
/// Lo que una función recibe en la pila y su firma no dice se le pierde a quien la llama, y también a quien llama a esta:
/// si el C de alguna no hace lo mismo, lo tiene que decir.
#[test]
fn los_argumentos_perdidos_se_avisan() {
    for con in ["gcc", "clang"] {
        for op in ["-O0", "-O2", "-O3"] {
            let d = tempfile::tempdir().unwrap();
            let bin = compila(d.path(), "zona", con, op);
            let (fs, i) = medir(&bin, "$P", d.path(), &[]);
            assert!(i.no_compila.is_empty(), "{}: {:?}", bin.display(), i.no_compila);
            let mal: Vec<_> = fs.iter().filter(|f| !f.igual && !avisa(&f.informe)).map(|f| format!("{} ({:?}): {}", f.nombre, f.informe.nivel, f.ve)).collect();
            assert!(mal.is_empty(), "{}: {mal:#?}", bin.display());
            let mal: Vec<_> = fs.iter().filter(|f| f.informe.limitaciones.iter().any(|l| l.contains("error interno"))).map(|f| &f.nombre).collect();
            assert!(mal.is_empty(), "{}: {mal:?}", bin.display());
            assert!(fs.iter().filter(|f| f.veces > 0).count() >= 8, "{}", bin.display());
        }
    }
}
/// Un `float` no se convierte por llevar restos encima, y un entero sacado de comparar reales es un entero.
#[test]
fn los_float_con_restos_no_se_convierten() { con_todos("simples", 4) }
/// El índice de una tabla que se relee de la pila se conserva, y una entrada imposible no trae a la función vecina.
#[test]
fn las_tablas_con_indice_en_la_pila_y_entradas_imposibles() { con_todos("tablas", 4) }
/// Entre la función y la vecina solo hay relleno: su cuerpo no puede acabar en el C de esta, ni darse por incorrecta.
#[test]
fn una_entrada_imposible_no_trae_la_funcion_vecina() {
    for op in ["-O2", "-O3"] {
        let d = tempfile::tempdir().unwrap();
        let b = std::fs::read(compila(d.path(), "tablas", "clang", op)).unwrap();
        let (p, i, _) = nativo::decompilar(&b, "tablas", &Opciones::default(), &Default::default()).unwrap();
        let k = p.funciones.iter().position(|f| f.nombre == "barre").unwrap();
        let c = p.funciones[k].c.as_ref().unwrap();
        assert!(c.contains("switch") && !c.contains("vecina"), "{c}");
        assert!(!i[k].diverge, "{:?}", i[k].contraejemplo);
        // Si la trae, le salen un tercer parámetro y los argumentos variables del `printf` de la otra.
        assert_eq!(c.lines().find(|l| l.contains(" barre(")).unwrap().matches(',').count(), 1, "{c}");
        assert!(!i[k].limitaciones.iter().any(|l| l.contains("argumentos variables")), "{:?}", i[k].limitaciones);
    }
}
/// Lo mismo en ARM64, emulado. Necesita la biblioteca de C de ARM64: LEV_ARM64 es su raíz.
#[test]
fn los_saltos_de_arm64_hacen_lo_mismo_que_el_original() {
    let Ok(raiz) = std::env::var("LEV_ARM64") else { return eprintln!("omitida: falta LEV_ARM64") };
    let fuente = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/injertos/saltos.c");
    let mias: Vec<String> = std::fs::read_to_string(&fuente).unwrap().lines().filter_map(|l| if l.starts_with([' ', '#', '/', '}']) { None } else { l.split('(').next()?.rsplit([' ', '*']).next().map(str::to_string) }).filter(|n| !n.is_empty() && n != "main").collect();
    for op in ["-O0", "-O2", "-O3"] {
        let d = tempfile::tempdir().unwrap();
        let bin = d.path().join("saltos");
        let s = Command::new("clang").args(["--target=aarch64-unknown-linux-gnueabi", &format!("--sysroot={raiz}"), &format!("--gcc-toolchain={raiz}"), "-static", "-no-pie", "-fuse-ld=lld", "-w", "-fwrapv", op, "-o"]).arg(&bin).arg(&fuente).arg("-lm").output().unwrap();
        assert!(s.status.success(), "{}", String::from_utf8_lossy(&s.stderr));
        todas_iguales(&bin, "", d.path(), &mias, 25);
    }
}

#[test]
#[ignore = "es una medida: necesita LEV_INJERTOS"]
fn medida() {
    let v = |n: &str| std::env::var(n).unwrap_or_default();
    let solo: Vec<String> = v("LEV_SOLO").split(',').filter(|x| !x.is_empty()).map(str::to_string).collect();
    for x in std::fs::read_to_string(v("LEV_INJERTOS")).unwrap().lines() {
        let (bin, orden) = x.split_once('\t').unwrap();
        let (orden, lista) = orden.split_once('\t').unwrap_or((orden, ""));
        let mut mias = solo.clone();
        if mias.is_empty() && !lista.is_empty() { mias = std::fs::read_to_string(lista).unwrap().lines().map(str::to_string).collect() }
        let bin = Path::new(bin);
        let n = bin.file_name().unwrap().to_string_lossy().into_owned();
        let tmp = tempfile::tempdir().unwrap();
        let d = if v("LEV_INJERTOS_SALE").is_empty() { tmp.path().to_path_buf() } else { let d = Path::new(&v("LEV_INJERTOS_SALE")).join(&n); std::fs::create_dir_all(&d).unwrap(); d };
        let ini = std::time::Instant::now();
        let (fs, i) = medir(bin, orden, &d, &mias);
        let usadas = fs.iter().filter(|f| f.veces > 0).count();
        let mal: Vec<_> = fs.iter().filter(|f| !f.igual).collect();
        let sin_c = i.p.funciones.iter().filter(|f| f.c.is_none()).count();
        println!("{n}: {} funciones, {sin_c} sin C, {} no compilan, {usadas} ejecutadas; distintas: {} avisadas y {} SIN AVISO; {:.0} s", i.p.funciones.len(), i.no_compila.len(),
            mal.iter().filter(|f| avisa(&f.informe)).count(), mal.iter().filter(|f| !avisa(&f.informe)).count(), ini.elapsed().as_secs_f32());
        i.no_compila.iter().for_each(|(n, e)| println!("  NO COMPILA {n}: {e}"));
        for f in mal {
            let i = &f.informe;
            println!("  {} {} {:?}{} {} | {}", if avisa(i) { "AVISADA" } else { "CALLADA" }, f.nombre, i.nivel, if i.diverge { " incorrecta" } else { "" }, f.ve, i.contraejemplo.clone().unwrap_or(i.limitaciones.join("; ")).chars().take(200).collect::<String>());
        }
        let nivel = |n: Nivel| fs.iter().filter(|f| f.informe.nivel == n && !f.informe.diverge).count();
        println!("  N1 {}, N2 {}, N3 {}, incorrectas {} ({} de ellas, iguales aquí)", nivel(Nivel::N1), nivel(Nivel::N2), nivel(Nivel::N3), fs.iter().filter(|f| f.informe.diverge).count(), fs.iter().filter(|f| f.informe.diverge && f.igual && f.veces > 0).count());
    }
}
