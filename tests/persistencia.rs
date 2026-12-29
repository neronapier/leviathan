//! Lo guardado y las correcciones, con programas pequeños que se compilan aquí y solo se analizan. Hace falta `gcc`.
#[path = "comun/contraste.rs"]
mod contraste;
use contraste::{carpeta, diferencias, Contraste};
use leviathan::analisis::Contenido;
use leviathan::correcciones::{buscar, Correcciones};
use leviathan::modelo::Programa;
use leviathan::persistencia::{self, Abierto};
use leviathan::verificar::{Informe, Nivel, Opciones};
use std::path::{Path, PathBuf};
use std::process::Command;

fn op() -> Opciones {
    Opciones { entradas: 60, ..Default::default() }
}
fn compilar(fuente: &str, opt: &str, d: &Path) -> PathBuf {
    let a = d.join(format!("{}_{}", Path::new(fuente).file_stem().unwrap().to_string_lossy(), &opt[1..]));
    let s = Command::new("gcc").args([opt, "-w", "-o"]).arg(&a).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(fuente)).arg("-lm").output().expect("hace falta gcc");
    assert!(s.status.success(), "{}", String::from_utf8_lossy(&s.stderr));
    a
}
struct Caso {
    _d: tempfile::TempDir,
    c: Contraste,
}
fn caso(fuente: &str, opt: &str, semilla: u64) -> Caso {
    let d = tempfile::tempdir().unwrap();
    let ruta = compilar(fuente, opt, d.path());
    Caso { c: Contraste::nuevo(&ruta, &d.path().join("salida"), op(), semilla), _d: d }
}
fn nativo(a: &Abierto) -> (&Programa, &[Informe]) {
    contraste::programas(a)[0]
}
/// El informe y el C de una función.
fn de<'a>(a: &'a Abierto, n: &str) -> (&'a Informe, &'a str) {
    let (p, i) = nativo(a);
    let k = p.funciones.iter().position(|f| f.id == n).unwrap_or_else(|| panic!("falta {n}"));
    (&i[k], p.funciones[k].c.as_deref().unwrap_or_default())
}
fn cambia(c: &Contraste, a: &Abierto, f: impl FnOnce(&mut Correcciones, &Programa) -> Result<(), String>) -> Abierto {
    persistencia::corregir(&c.dir, |x| f(x, nativo(a).0)).unwrap();
    c.abrir(false)
}

#[test]
fn reabrir_da_lo_mismo_sin_repetir() {
    let Caso { _d, c } = caso("persistencia/cuentas.c", "-O2", 1);
    let a = c.abrir(false);
    assert!(!a.guardado && a.calculadas > 5);
    let antes = carpeta(&c.dir);
    let b = c.abrir(false);
    assert!(b.guardado && b.calculadas == 0);
    assert_eq!(postcard::to_allocvec(&a.docs).unwrap(), postcard::to_allocvec(&b.docs).unwrap());
    assert!(diferencias(&antes, &carpeta(&c.dir)).is_empty());
    // Si alguien toca o quita lo que se entregó, no se da por bueno.
    std::fs::write(c.dir.join("informe.json"), "{}").unwrap();
    assert!(!c.abrir(false).guardado);
    assert!(diferencias(&antes, &carpeta(&c.dir)).is_empty());
    // En otra carpeta sigue valiendo, con sus rutas cambiadas.
    let otra = c.dir.with_file_name("mudada");
    std::fs::rename(&c.dir, &otra).unwrap();
    let m = persistencia::abrir(&c.ruta, &otra, &op(), false, &Default::default()).unwrap();
    assert!(m.guardado && m.docs.iter().all(|d| d.dir.starts_with(&otra)));
}

#[test]
fn lo_danado_o_de_otro_se_repite() {
    let Caso { _d, c } = caso("persistencia/cuentas.c", "-O1", 1);
    c.abrir(false);
    let bueno = carpeta(&c.dir);
    let (an, me) = (c.dir.join("analisis.lev"), c.dir.join("memoria.lev"));
    let (a, m) = (std::fs::read(&an).unwrap(), std::fs::read(&me).unwrap());
    let mut azar = contraste::Azar(5);
    let mut danos: Vec<Box<dyn Fn(&[u8]) -> Vec<u8>>> = vec![
        Box::new(|_| vec![]),
        Box::new(|_| b"no es un analisis".to_vec()),
        Box::new(|b| b[..b.len() / 2].to_vec()),
        Box::new(|b| b[..b.len() - 1].to_vec()),
        Box::new(|b| [b, b"cola"].concat()),
        // La versión va detrás de los ocho bytes de la marca.
        Box::new(|b| { let mut b = b.to_vec(); b[8] ^= 1; b }),
    ];
    for _ in 0..8 {
        let (k, bit) = (azar.n(a.len().min(m.len())), azar.n(8));
        danos.push(Box::new(move |b| { let mut b = b.to_vec(); let k = k % b.len(); b[k] ^= 1 << bit; b }));
    }
    for (k, dano) in danos.iter().enumerate() {
        std::fs::write(&an, dano(&a)).unwrap();
        std::fs::write(&me, dano(&m)).unwrap();
        let x = c.abrir(false);
        assert!(!x.guardado && x.calculadas > 5, "daño {k}");
        let d = diferencias(&bueno, &carpeta(&c.dir));
        assert!(d.is_empty(), "daño {k}: {d:?}");
    }
    // Lo guardado de otro archivo o con otras opciones no sirve.
    let mut otras = op();
    otras.entradas = 61;
    let x = persistencia::abrir(&c.ruta, &c.dir, &otras, false, &Default::default()).unwrap();
    assert!(!x.guardado && x.calculadas > 5);
    assert!(!c.abrir(false).guardado);
    let mut b = std::fs::read(&c.ruta).unwrap();
    b.push(0);
    std::fs::write(&c.ruta, b).unwrap();
    let x = c.abrir(false);
    assert!(!x.guardado && x.calculadas > 5);
}

#[test]
fn lo_incremental_es_identico_a_lo_completo() {
    for (fuente, opt, semilla, saturar) in [("persistencia/cuentas.c", "-O0", 1, false), ("persistencia/cuentas.c", "-O2", 2, true), ("programas/cola.c", "-O2", 3, false), ("programas/calculadora.c", "-O1", 4, false)] {
        let Caso { _d, mut c } = caso(fuente, opt, semilla);
        c.op.saturar = saturar;
        let mut a = c.abrir(false);
        for k in 0..40 {
            let (b, p) = c.corregir(&a);
            let d = c.comparar();
            assert!(d.is_empty(), "{fuente} {opt}, corrección {k} ({}):\n{}", p.que, d.join("\n"));
            a = b;
        }
    }
}

#[test]
fn las_correcciones_sobreviven_y_no_suben_el_nivel() {
    let Caso { _d, c } = caso("persistencia/cuentas.c", "-O2", 1);
    let a = c.abrir(false);
    let dir = |a: &Abierto, n: &str| buscar(nativo(a).0, n).unwrap();
    let nivel = |a: &Abierto, n: &str| de(a, n).0.nivel;
    let (mezclar, sumar, ingresar) = (dir(&a, "mezclar"), nivel(&a, "sumar"), nivel(&a, "ingresar"));
    assert!(nivel(&a, "mezclar") >= Nivel::N2 && ingresar >= Nivel::N2);

    // Un nombre no obliga a calcular nada, y llega a quien la usa y al proyecto.
    let b = cambia(&c, &a, |x, p| x.nombrar(p, mezclar, "combinar"));
    assert_eq!(b.calculadas, 0);
    assert!(de(&b, "sumar").1.contains("combinar(") && nivel(&b, "combinar") == nivel(&a, "mezclar"));
    let proyecto = b.docs.iter().find_map(|d| if let Contenido::Proyecto { proyecto, .. } = &d.contenido { Some(proyecto) } else { None }).unwrap();
    assert!(proyecto.archivos.iter().filter_map(|x| proyecto.texto(&x.ruta)).any(|t| t.contains("combinar(")));

    // Una firma falsa que el código no contradice a la vista: devuelve 64 bits y el usuario dice que son 32.
    let f = cambia(&c, &b, |x, p| x.firmar(p, mezclar, "int combinar(int64_t a, int64_t b)"));
    let (i, t) = de(&f, "combinar");
    assert!(!i.correcciones.is_empty(), "no se marca");
    if t.contains("int combinar(") { assert!(i.nivel <= Nivel::N1 && nivel(&f, "sumar") <= sumar.min(Nivel::N1), "{:?} {:?}", i.nivel, nivel(&f, "sumar")) }
    // Y una que el código contradice no se aplica.
    let g = cambia(&c, &f, |x, p| x.firmar(p, dir(&f, "rendir"), "double rendir(void)"));
    assert!(de(&g, "rendir").0.correcciones.iter().any(|x| x.contains("no se aplica")), "{:?}", de(&g, "rendir").0.correcciones);

    // Nombres de un tipo y de un dato, por su identidad.
    let tipo = nativo(&g).0.tipos.iter().find(|t| lev_proyecto::Ancla::de(t).is_some() && t.campos.len() > 1).expect("hay una estructura").nombre.clone();
    let h = cambia(&c, &g, |x, p| x.nombrar_tipo(p, &tipo, None, "cuenta"));
    let desp = nativo(&h).0.tipos.iter().find(|t| t.nombre == "cuenta").unwrap().campos[0].desp;
    let h = cambia(&c, &h, |x, p| x.nombrar_tipo(p, "cuenta", Some(desp), "saldo"));
    let total = nativo(&h).0.globales.iter().find(|g| g.nombre == "total").expect("hay un dato").dir;
    let h = cambia(&c, &h, |x, p| x.nombrar_dato(p, total, "suma_de_todo"));
    let guardadas = std::fs::read_to_string(c.dir.join("correcciones.json")).unwrap();
    for id in [format!("f@{mezclar:x}"), format!("d@{total:x}"), "t@".into()] { assert!(guardadas.contains(&id), "{id}\n{guardadas}") }

    // Hecho todo de nuevo, siguen ahí.
    let z = c.abrir(true);
    assert!(!z.guardado);
    assert_eq!(postcard::to_allocvec(&h.docs).unwrap(), postcard::to_allocvec(&z.docs).unwrap());
    let p = nativo(&z).0;
    assert!(p.tipos.iter().any(|t| t.nombre == "cuenta" && t.campos.iter().any(|c| c.nombre == "saldo")));
    assert!(p.cabecera.contains("struct cuenta {") && de(&z, "ingresar").1.contains("suma_de_todo"));

    // Sin correcciones, lo de siempre.
    persistencia::corregir(&c.dir, |x| { *x = Default::default(); Ok(()) }).unwrap();
    assert_eq!(postcard::to_allocvec(&c.abrir(false).docs).unwrap(), postcard::to_allocvec(&a.docs).unwrap());
}

#[test]
fn correcciones_ilegibles_se_apartan() {
    let Caso { _d, c } = caso("persistencia/cuentas.c", "-O1", 1);
    let a = c.abrir(false);
    for t in ["{", "{\"version\": 99}", "[3, 4]", "{\"programas\": {\"x\": 3}}"] {
        std::fs::write(c.dir.join("correcciones.json"), t).unwrap();
        let b = c.abrir(false);
        assert!(b.avisos.iter().any(|x| x.contains("correcciones")), "{t}: {:?}", b.avisos);
        assert_eq!(postcard::to_allocvec(&a.docs).unwrap(), postcard::to_allocvec(&b.docs).unwrap());
    }
    assert_eq!(std::fs::read_dir(&c.dir).unwrap().filter(|e| e.as_ref().unwrap().file_name().to_string_lossy().contains("apartado")).count(), 4);
}

#[test]
fn una_estructura_nueva_llega_a_todas_partes() {
    let Caso { _d, c } = caso("persistencia/cuentas.c", "-O2", 1);
    let a = c.abrir(false);
    let (mezclar, rendir) = (buscar(nativo(&a).0, "mezclar").unwrap(), buscar(nativo(&a).0, "rendir").unwrap());
    let niveles = |a: &Abierto| nativo(a).1.iter().map(|i| i.nivel).collect::<Vec<_>>();

    // Definirla no cambia nada más: queda declarada y en el grafo, sin que nadie la use.
    let b = cambia(&c, &a, |x, p| x.definir(p, "struct ficha { long haber; int clave; int veces; struct ficha *otra; double premio; /* fin */ };").map(|_| ()));
    let tipo = |a: &Abierto, n: &str| nativo(a).0.tipos.iter().find(|t| t.nombre == n).cloned();
    assert_eq!(tipo(&b, "ficha").unwrap().campos.iter().map(|c| (c.desp, &c.nombre[..])).collect::<Vec<_>>(), [(0, "haber"), (8, "clave"), (12, "veces"), (16, "otra"), (24, "premio")]);
    let en = |a: &Abierto, id: &str| { let g = a.grafo().unwrap(); g.por_id(id).map(|n| (g.nodos[n as usize].nombre.clone(), g.quien_usa(n).iter().map(|u| g.nodos[u.quien as usize].nombre.clone()).collect::<Vec<_>>())) };
    assert_eq!(en(&b, "t@u1").unwrap().0, "ficha");

    // Puesta en un parámetro, se extiende a quienes comparten el objeto, con sus campos en el código.
    let d = cambia(&c, &b, |x, p| x.firmar(p, rendir, "double rendir(struct ficha *f, double plazo)"));
    let (i, t) = de(&d, "rendir");
    assert!(t.contains("struct ficha *f") && t.contains("f->haber") && t.contains("f->premio"), "{t}\n{:?}", i.correcciones);
    assert!(de(&d, "sumar").1.contains("->otra") && nativo(&d).0.cabecera.contains("struct ficha {"), "{}", de(&d, "sumar").1);
    assert_eq!(niveles(&d), niveles(&a));
    let (_, usan) = en(&d, "t@u1").unwrap();
    for f in ["rendir", "abrir", "ingresar", "sumar"] { assert!(usan.iter().any(|x| x == f), "{f}: {usan:?}") }
    assert_eq!(en(&d, "k@u1+18").unwrap().0, "ficha.premio");

    // Cambiar un campo de la definición cambia todo lo que lo usa; el puntero sigue puesto.
    let e = cambia(&c, &d, |x, p| x.definir(p, "struct ficha { long haber; int clave; int veces; struct ficha *otra; double interes; char nota[12]; }").map(|_| ()));
    assert!(de(&e, "rendir").1.contains("f->interes") && nativo(&e).0.cabecera.contains("nota[12]"));
    // La que se usa no se puede quitar.
    assert!(persistencia::corregir(&c.dir, |x| x.quitar_estructura(nativo(&e).0, "ficha")).is_err());

    // Un parámetro que la función usa como número no pasa a ser un puntero, y se dice o se deja en lo que era.
    let f = cambia(&c, &e, |x, p| x.firmar(p, mezclar, "int64_t mezclar(struct ficha *a, int64_t b)"));
    let (i, t) = de(&f, "mezclar");
    assert!(t.contains("struct ficha *") || i.correcciones.iter().any(|x| x.contains("no se aplica")), "{t}\n{:?}", i.correcciones);
    assert!(!i.diverge);

    // Un dato: `primera` apunta a una.
    let primera = nativo(&f).0.globales.iter().find(|g| g.nombre == "primera").unwrap().dir;
    let g = cambia(&c, &f, |x, p| x.tipar_dato(p, primera, "struct ficha *"));
    let z = c.abrir(true);
    assert_eq!(postcard::to_allocvec(&g.docs).unwrap(), postcard::to_allocvec(&z.docs).unwrap());

    // Sin nada que la cite se quita, y todo vuelve a ser lo de siempre.
    let h = cambia(&c, &g, |x, p| { x.firmar(p, rendir, "")?; x.firmar(p, mezclar, "")?; x.tipar_dato(p, primera, "")?; x.quitar_estructura(p, "ficha") });
    assert_eq!(postcard::to_allocvec(&h.docs).unwrap(), postcard::to_allocvec(&a.docs).unwrap());

    // Lo que no se entiende se rechaza con su motivo.
    for t in ["struct", "struct x {", "struct x { int a, b; }", "struct x { int a:3; }", "struct x { struct y b; }", "struct x { int a; int a; }", "struct x { int a[0]; }", "struct x { int a[99999999]; }", "struct x { }", "struct main { int a; }", "struct x { struct nadie *a; }", "struct x { int a; } /* ", "struct é { int a; }", "struct mezclar { int a; }", "struct x { void a; }"] {
        assert!(persistencia::corregir(&c.dir, |x| x.definir(nativo(&h).0, t).map(|_| ())).is_err(), "{t}");
    }
}

#[test]
fn un_dato_solo_pierde_su_nombre_si_es_del_preludio() {
    let Caso { _d, c } = caso("persistencia/datos.c", "-O1", 1);
    c.abrir(false);
    // Los nombres de los datos se ponen en lo que se entrega, no en cada función suelta.
    let t: String = carpeta(&c.dir).into_iter().filter(|(r, _)| r.extension().is_some_and(|e| e == "c")).map(|(_, b)| String::from_utf8(b).unwrap()).collect();
    let dato = |n: &str| t.lines().any(|l| l.starts_with("#define ") && l.contains(&format!("datos_variables.m_{n}")));
    // Uno muy corto lleva detrás su dirección.
    assert!(dato("registros") && dato("rot_") && !dato("par64"), "{}", t.lines().filter(|l| l.contains("datos_variables.")).collect::<Vec<_>>().join("\n"));
}
