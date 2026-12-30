//! Compilar, cargar y comprobar que se recupera lo que decía el código.

mod comun;
use comun::compilar;
use std::process::Command;
use lev_binario::depuracion::{Tipo, Ubicacion};
use lev_binario::prototipos::{ClaseTipo, Plataforma, buscar, cuantas, no_retorna};
use lev_binario::*;

fn por_nombre<'a>(b: &'a Binario, n: &str) -> &'a Candidata {
    b.funciones.iter().find(|f| f.nombre.as_deref() == Some(n)).unwrap_or_else(|| panic!("falta {n}"))
}

/// Las mismas funciones con símbolos y sin ellos.
fn sin_simbolos(prueba: &str, cc: &str, strip: &str, op: &[&str], esperadas: &[&str]) {
    let Some(con) = compilar(prueba, "con", cc, op) else { return };
    let con = cargar(&con).unwrap();
    let d = comun::carpeta(prueba);
    let r = std::process::Command::new(strip).arg(d.join("con")).arg("-o").arg(d.join("sin")).status();
    assert!(r.unwrap().success());
    let sin = cargar(&std::fs::read(d.join("sin")).unwrap()).unwrap();
    for n in esperadas {
        let f = por_nombre(&con, n);
        assert!(sin.funcion(f.dir).is_some(), "{prueba}: {n} no se encuentra sin símbolos");
    }
    for f in &sin.funciones {
        assert!(con.funcion(f.dir).is_some(), "{prueba}: {:#x} ({:?}) es falsa", f.dir, f.origen);
    }
    assert!(sin.funcion(por_nombre(&con, "fallar").dir).unwrap().no_retorna, "{prueba}: fallar() no vuelve");
    assert!(!sin.funcion(por_nombre(&con, "caso").dir).unwrap().no_retorna);
    for t in ["hola desde la prueba", "cuatro"] {
        assert!(sin.cadenas.iter().any(|c| c.texto == t), "{prueba}: falta la cadena {t:?}");
    }
}

const PROPIAS: [&str; 6] = ["main", "area", "caso", "fallar", "suma", "resta"];

#[test]
fn elf_sin_simbolos() {
    let sin_eh = "-fno-asynchronous-unwind-tables";
    sin_simbolos("gcc-o2", "gcc", "strip", &["-O2"], &PROPIAS);
    sin_simbolos("gcc-sin-eh", "gcc", "strip", &["-O2", sin_eh], &PROPIAS);
    sin_simbolos("gcc-nopie", "gcc", "strip", &["-O1", "-no-pie", "-fno-pie", sin_eh], &PROPIAS);
    sin_simbolos("gcc-m32", "gcc", "strip", &["-O2", "-m32", sin_eh], &PROPIAS);
    sin_simbolos("clang-sin-eh", "clang", "strip", &["-O2", sin_eh], &PROPIAS);
}

#[test]
fn pe_sin_simbolos() {
    sin_simbolos("mingw64", "x86_64-w64-mingw32-gcc", "x86_64-w64-mingw32-strip", &["-O2"], &PROPIAS);
    sin_simbolos("mingw32", "i686-w64-mingw32-gcc", "i686-w64-mingw32-strip", &["-O2"], &PROPIAS);
}

#[test]
fn importaciones() {
    // Con CET el compilador llama a `.plt.sec`; con `-fno-plt`, directamente a través de la GOT.
    for (n, op) in [("cet", &["-fcf-protection", "-Wl,-z,ibtplt"][..]), ("perezosa", &["-Wl,-z,lazy"]), ("sin-plt", &["-fno-plt"]), ("m32", &["-m32"])] {
        let Some(b) = compilar("importaciones", n, "gcc", &[&["-O2"], op].concat()) else { continue };
        let b = cargar(&b).unwrap();
        for f in ["strlen", "exit", "rand", "puts"] {
            let i = b.importaciones.iter().find(|i| i.nombre == f).unwrap_or_else(|| panic!("{n}: falta {f}"));
            assert!(i.biblioteca.starts_with("libc.so"), "{n}: {f} viene de {:?}", i.biblioteca);
            assert!(i.ranura.is_some());
            assert_eq!(i.trampolin.is_some(), n != "sin-plt", "{n}: trampolín de {f}");
            if let Some(t) = i.trampolin {
                assert!(b.es_codigo(t));
            }
        }
    }
    let Some(b) = compilar("importaciones", "pe.exe", "x86_64-w64-mingw32-gcc", &["-O2"]) else { return };
    let b = cargar(&b).unwrap();
    assert!(b.importaciones.iter().any(|i| i.nombre == "GetLastError" && i.biblioteca.eq_ignore_ascii_case("kernel32.dll") && i.ranura.is_some()));
}

/// En un programa estático `strlen` se elige al cargar: la ranura no lleva a quien elige, sino a una `strlen`.
#[test]
fn las_que_se_eligen_al_cargar_son_importaciones() {
    for (n, op) in [("estatico", &["-static"][..]), ("propia", &["-DPROPIA"])] {
        let fuente = "#include <string.h>\n#include <stdio.h>\nstatic int una(int x) { return x + 1; }\nstatic int (*elige(void))(int) { return una; }\nint suma(int) __attribute__((ifunc(\"elige\")));\nint main(int n, char **v) { printf(\"%zu\", strlen(v[0])); return suma(n); }\n";
        let d = comun::carpeta("elegidas");
        let (c, p) = (d.join(format!("{n}.c")), d.join(n));
        std::fs::write(&c, fuente).unwrap();
        if !Command::new("gcc").args(op).args(["-O1", "-o"]).arg(&p).arg(&c).status().is_ok_and(|s| s.success()) { eprintln!("{n}: no se puede compilar aquí"); continue }
        let b = cargar(&std::fs::read(&p).unwrap()).unwrap();
        for f in if n == "estatico" { &["strlen", "suma"][..] } else { &["suma"] } {
            let i = b.importaciones.iter().find(|i| i.nombre == *f).unwrap_or_else(|| panic!("{n}: falta {f}"));
            assert!(i.trampolin.is_some() && b.leer(i.ranura.unwrap()) == Some([0u8; 8]), "{n}: {f}");
        }
    }
}

#[test]
fn reubicaciones() {
    for (n, cc, op) in [("pie", "gcc", &["-O2", "-pie", "-fPIE"][..]), ("relr", "gcc", &["-O2", "-pie", "-fPIE", "-Wl,-z,pack-relative-relocs"]), ("m32", "gcc", &["-O2", "-m32"]), ("pe.exe", "x86_64-w64-mingw32-gcc", &["-O2"]), ("objeto.o", "gcc", &["-O2", "-c"]), ("objeto.obj", "x86_64-w64-mingw32-gcc", &["-O2", "-c"])] {
        let Some(b) = compilar("reubicaciones", n, cc, op) else { continue };
        let b = cargar(&b).unwrap();
        let s = |n: &str| b.simbolos.iter().find(|s| s.nombre == n).unwrap_or_else(|| panic!("falta {n}")).dir;
        let paso = b.arquitectura.bytes_puntero() as u64;
        assert_eq!(b.puntero(s("tabla")), Some(s("suma")), "{n}");
        assert_eq!(b.puntero(s("tabla") + paso), Some(s("resta")), "{n}");
        assert!(b.desde(b.puntero(s("mensaje")).unwrap()).unwrap().starts_with(b"hola desde la prueba\0"), "{n}");
    }
}

fn comprobar_depuracion(b: &Binario, n: &str) {
    let d = b.depuracion.as_ref().unwrap_or_else(|| panic!("{n}: sin depuración: {:?}", b.notas));
    let f = d.funciones.iter().find(|f| f.nombre == "area").unwrap();
    assert_eq!(f.parametros.iter().map(|p| p.nombre.as_str()).collect::<Vec<_>>(), ["p", "c", "nombre"], "{n}");
    assert_eq!(d.texto(f.retorno), "double", "{n}");
    assert_eq!(d.texto(f.parametros[2].tipo), "const char *", "{n}");
    assert!(f.parametros.iter().all(|p| p.ubicacion != Ubicacion::Ninguna), "{n}: {:?}", f.parametros);
    let Some(Tipo::Puntero(Some(p))) = f.parametros[0].tipo.map(|t| &d.tipos[t as usize]) else { panic!("{n}: p no es puntero") };
    let Tipo::Agregado { nombre, tam, miembros, .. } = &d.tipos[*p as usize] else { panic!("{n}: p no apunta a una estructura") };
    assert!(nombre.ends_with("punto"), "{n}: {nombre}");
    assert_eq!(*tam, 32, "{n}");
    let m: Vec<_> = miembros.iter().map(|m| (m.nombre.as_str(), m.desp, m.bits.map(|b| b.1))).collect();
    assert_eq!(m[..3], [("x", 0, None), ("y", 8, None), ("sig", 16, None)], "{n}");
    assert_eq!((m[3].0, m[3].2, m[4].0, m[4].2), ("a", Some(3), "b", Some(5)), "{n}");
    let primer = |m: &depuracion::Miembro| m.desp * 8 + u64::from(m.bits.unwrap().0);
    assert_eq!((primer(&miembros[3]), primer(&miembros[4])), (192, 195), "{n}");
    assert!(d.tipos.iter().any(|t| matches!(t, Tipo::Enumeracion { valores, .. } if valores.contains(&("VERDE".into(), 7)))), "{n}");
    let linea = 1 + comun::PROGRAMA.lines().position(|l| l.contains("double area(")).unwrap() as u32;
    let l = d.linea(f.dir).unwrap_or_else(|| panic!("{n}: sin línea"));
    // Optimizado, la misma dirección puede corresponder ya a la primera sentencia.
    // CodeView no guarda la línea de la declaración.
    assert_eq!(f.linea, if n == "pdb" { 0 } else { linea }, "{n}");
    assert!((linea..=linea + 1).contains(&l.linea) && d.archivos[l.archivo as usize].ends_with(".c"), "{n}: {l:?}");
    assert!(d.globales.iter().any(|g| g.nombre == "mensaje" && matches!(g.ubicacion, Ubicacion::Direccion(x) if b.region(x).is_some())), "{n}");
}

#[test]
fn dwarf() {
    for (n, cc, op) in [("dw5", "gcc", &["-O0", "-g", "-gdwarf-5"][..]), ("dw4", "gcc", &["-O2", "-g", "-gdwarf-4"]), ("clang", "clang", &["-O1", "-g"]), ("comprimido", "gcc", &["-g", "-gz"]), ("objeto.o", "gcc", &["-g", "-c"]), ("pe.exe", "x86_64-w64-mingw32-gcc", &["-g"])] {
        let Some(b) = compilar("dwarf", n, cc, op) else { continue };
        comprobar_depuracion(&cargar(&b).unwrap(), n);
    }
}

#[test]
fn pdb() {
    // Sin las bibliotecas de Microsoft: las funciones externas quedan sin resolver a propósito.
    let op = ["--target=x86_64-pc-windows-msvc", "-O0", "-g", "-gcodeview", "-nostdinc", "-Icab", "-fuse-ld=lld", "-nostdlib", "-Wl,/entry:main,/debug,/pdb:p.pdb,/force:unresolved,/subsystem:console"];
    comun::cabeceras("pdb");
    let Some(b) = compilar("pdb", "p.exe", "clang", &op) else { return };
    let p = std::fs::read(comun::carpeta("pdb").join("p.pdb")).unwrap();
    assert!(cargar(&b).unwrap().pdb.unwrap().ruta.ends_with("p.pdb"));
    let x = cargar_con_pdb(&b, Some(&p)).unwrap();
    comprobar_depuracion(&x, "pdb");
    // Un PDB ajeno se rechaza y se dice.
    let mut otro = b.clone();
    let i = otro.windows(4).position(|w| w == b"RSDS").unwrap();
    otro[i + 6] ^= 0x55;
    let x = cargar_con_pdb(&otro, Some(&p)).unwrap();
    assert!(x.depuracion.is_none() && x.notas.iter().any(|n| n.contains("PDB")));
}

#[test]
fn nombres() {
    use lev_binario::nombres::legible;
    let l = |n, f| legible(n, f, Arquitectura::X86_64);
    assert_eq!(l("_ZNSt6vectorIiSaIiEE9push_backERKi", Formato::Elf), "std::vector<int, std::allocator<int> >::push_back(int const&)");
    assert_eq!(l("_ZN4core3fmt9Formatter9write_str17h0123456789abcdefE", Formato::Elf), "core::fmt::Formatter::write_str");
    assert_eq!(l("?area@Figura@@UEBANXZ", Formato::Pe), "public: virtual double __cdecl Figura::area(void) const");
    assert_eq!(l("_$s4main3fooyySiF", Formato::MachO), "main.foo(Swift.Int) -> ()");
    assert_eq!(l("__ZN3uno3dosEv", Formato::MachO), "uno::dos()");
    assert_eq!(l("strlen@GLIBC_2.2.5", Formato::Elf), "strlen");
    assert_eq!(legible("_ExitProcess@4", Formato::Pe, Arquitectura::X86), "ExitProcess");
}

#[test]
fn prototipos() {
    let (p, w) = cuantas();
    // La edición libre conoce menos, y no de qué biblioteca de Windows viene cada una.
    let (minimo, kernel32) = if cfg!(feature = "libre") { ((1500, 11_000), "") } else { ((4000, 20_000), "KERNEL32.dll") };
    assert!(p > minimo.0 && w > minimo.1, "{p} {w}");
    let f = buscar("printf", Plataforma::Posix).unwrap();
    assert!(f.variadica && !f.no_retorna && f.parametros.len() == 1 && f.parametros[0].1.clase == ClaseTipo::Puntero);
    let f = buscar("mmap", Plataforma::Posix).unwrap();
    // musl no da nombre a los parámetros.
    let nombres = if cfg!(feature = "libre") { [""; 6] } else { ["addr", "len", "prot", "flags", "fd", "offset"] };
    assert_eq!(f.parametros.iter().map(|p| p.0).collect::<Vec<_>>(), nombres);
    assert_eq!(f.parametros.iter().map(|p| p.1.clase).collect::<Vec<_>>(), [ClaseTipo::Puntero, ClaseTipo::Palabra(false), ClaseTipo::Entero(32, true), ClaseTipo::Entero(32, true), ClaseTipo::Entero(32, true), ClaseTipo::Palabra(true)]);
    let f = buscar("CreateFileW", Plataforma::Windows).unwrap();
    assert_eq!((f.biblioteca, f.parametros.len(), f.parametros[0].1.texto, f.parametros[1].1.clase), (kernel32, 7, "LPCWSTR", ClaseTipo::Entero(32, false)));
    assert_eq!(buscar("strtol", Plataforma::Posix).unwrap().retorno.clase, ClaseTipo::Palabra(true));
    // `off64_t` tiene 64 bits aunque el programa sea de 32.
    assert_eq!(buscar("fseeko64", Plataforma::Posix).unwrap().parametros[1].1.clase, ClaseTipo::Entero(64, true));
    assert_eq!(buscar("strtol", Plataforma::Windows).unwrap().retorno.clase, ClaseTipo::Entero(32, true));
    assert_eq!(buscar("sin", Plataforma::Posix).unwrap().retorno.clase, ClaseTipo::Flotante(64));
    for n in ["exit", "abort", "_exit", "longjmp", "__stack_chk_fail", "__cxa_throw", "_Unwind_Resume", "pthread_exit", "__assert_fail"] {
        assert!(no_retorna(n, Plataforma::Posix), "{n}");
    }
    for n in ["ExitProcess", "exit", "_CxxThrowException", "FreeLibraryAndExitThread"] {
        assert!(no_retorna(n, Plataforma::Windows), "{n}");
    }
    assert!(!no_retorna("printf", Plataforma::Posix) && !no_retorna("RaiseException", Plataforma::Windows));
}

#[test]
fn determinista() {
    let Some(b) = compilar("determinista", "p", "gcc", &["-O2", "-g", "-static", "-fno-asynchronous-unwind-tables"]) else { return };
    let uno = format!("{:?}", cargar(&b).unwrap());
    for hilos in [1, 2, 7] {
        let g = rayon::ThreadPoolBuilder::new().num_threads(hilos).build().unwrap();
        assert!(uno == g.install(|| format!("{:?}", cargar(&b).unwrap())), "con {hilos} hilos sale distinto");
    }
}

#[test]
fn mach_o_universal() {
    comun::cabeceras("universal");
    let partes: Vec<_> = [("arm64", 0x0100_000cu32), ("x86_64", 0x0100_0007)]
        .iter()
        .filter_map(|(a, cpu)| Some((*cpu, compilar("universal", a, "clang", &[&format!("--target={a}-apple-macos13"), "-O2", "-c", "-Icab", "-nostdinc"])?)))
        .collect();
    let [(ca, a), (cb, b)] = &partes[..] else { return };
    let mut u = vec![0u8; 4096];
    let campos = [0xcafe_babe, 2, *ca, 0, 4096, a.len() as u32, 12, *cb, 3, (4096 + a.len()).next_multiple_of(4096) as u32, b.len() as u32, 12];
    for (i, c) in campos.iter().enumerate() {
        u[i * 4..i * 4 + 4].copy_from_slice(&c.to_be_bytes());
    }
    u.extend_from_slice(a);
    u.resize(u.len().next_multiple_of(4096), 0);
    u.extend_from_slice(b);
    let x = cargar(&u).unwrap();
    assert!(!x.notas.is_empty(), "hay que decir qué arquitectura se eligió");
    for n in ["main", "area", "caso", "fallar"] {
        por_nombre(&x, n);
    }
}

/// PLT de ARM64: cada entrada se asocia a su importación, y ni la cabecera ni una función que salta por una tabla lo son.
#[test]
fn plt_de_arm64() {
    const FUENTE: &str = r#"
int puts(const char *); int rand(void);
int usa(int n) { return puts("hola") + rand() + n; }
__asm__(".globl por_tabla\n.type por_tabla, %function\npor_tabla:\n adrp x8, tabla\n add x8, x8, :lo12:tabla\n ldr x8, [x8, x0, lsl #3]\n br x8\n .size por_tabla, .-por_tabla\n"
        ".globl corta\n.type corta, %function\ncorta:\n adrp x8, :got:puts\n ldr x8, [x8, :got_lo12:puts]\n add x0, x0, #1\n br x8\n .size corta, .-corta\n"
        ".section .data.rel.ro,\"aw\"\n.p3align 3\ntabla: .xword usa, corta\n.text\n");
"#;
    let d = comun::carpeta("plt_arm64");
    std::fs::write(d.join("p.c"), FUENTE).unwrap();
    for (nombre, mas) in [("normal", &[][..]), ("bti", &["-Wl,-z,force-bti"]), ("pac", &["-Wl,-z,pac-plt"]), ("ambas", &["-Wl,-z,force-bti", "-Wl,-z,pac-plt"])] {
        let r = std::process::Command::new("clang").current_dir(&d).args(["--target=aarch64-linux-gnu", "-O2", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=lld", "p.c", "-o", nombre]).args(mas).output();
        if !r.as_ref().is_ok_and(|r| r.status.success()) {
            eprintln!("se salta plt_de_arm64 {nombre}: {r:?}");
            continue;
        }
        let b = cargar(&std::fs::read(d.join(nombre)).unwrap()).unwrap();
        let plt = b.regiones.iter().find(|r| r.nombre == ".plt").unwrap();
        let t: Vec<u64> = ["puts", "rand"].iter().map(|n| b.importaciones.iter().find(|i| i.original == *n && i.trampolin.is_some()).and_then(|i| i.trampolin).unwrap_or_else(|| panic!("{nombre}: {n} sin trampolín"))).collect();
        // Tras los 32 bytes de la cabecera, cada entrada empieza donde el enlazador la puso.
        assert!(t[0] != t[1] && t.iter().all(|d| *d >= plt.dir + 32 && *d < plt.fin() && (d - plt.dir) % 8 == 0), "{nombre}: {t:x?}");
        for n in ["por_tabla", "corta"] {
            let f = por_nombre(&b, n).dir;
            assert!(b.importaciones.iter().all(|i| i.trampolin != Some(f)), "{nombre}: {n} no es un trampolín");
        }
    }
}
/// El trampolín es la entrada de la PLT, no el relleno que la precede.
#[test]
fn plt_sin_relleno() {
    for op in [&["-O2", "-fcf-protection=none"][..], &["-O2", "-m32", "-fcf-protection=none"], &["-O2"]] {
        let Some(b) = compilar("plt_relleno", "p", "gcc", op) else { continue };
        let b = cargar(&b).unwrap();
        let v: Vec<_> = b.importaciones.iter().filter_map(|i| i.trampolin).collect();
        assert!(!v.is_empty() && v.iter().all(|d| !matches!(b.leer::<2>(*d), Some([0x0f, 0x1f] | [0x66, _] | [0x90, _]))), "{op:?}: {v:x?}");
    }
}
/// En una biblioteca, las llamadas a sus propias funciones exportadas también pasan por la PLT: se sabe a cuál va cada entrada.
#[test]
fn plt_hacia_funciones_propias() {
    for (n, op) in [("normal", &["-O2", "-shared", "-fPIC", "-fcf-protection=none"][..]), ("cet", &["-O2", "-shared", "-fPIC", "-fcf-protection", "-Wl,-z,ibtplt"]), ("m32", &["-O2", "-shared", "-fPIC", "-m32"])] {
        let Some(b) = compilar("plt_propia", n, "gcc", op) else { continue };
        let b = cargar(&b).unwrap();
        for f in ["area", "caso", "fallar"] {
            let d = por_nombre(&b, f).dir;
            let v: Vec<u64> = b.enlaces.iter().filter(|e| e.1 == d).map(|e| e.0).collect();
            assert!(v.len() == 1 && v[0] != d && b.es_codigo(v[0]), "{n}: {f} en {d:x}: {:x?}", b.enlaces);
        }
        assert!(b.importaciones.iter().filter_map(|i| i.trampolin).all(|t| b.enlaces.iter().all(|e| e.0 != t)), "{n}: una importación no es propia");
    }
}
