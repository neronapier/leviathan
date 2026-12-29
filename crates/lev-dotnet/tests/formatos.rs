//! Envoltorios del ensamblado: archivo único, lanzador, Webcil, ReadyToRun, IL retirado y NativeAOT.
mod comun;


fn textos(s: &lev_comun::Salida) -> Vec<(&str, &str)> {
    s.archivos.iter().map(|a| (a.ruta.as_str(), a.texto.as_str())).filter(|a| a.0.ends_with(".cs")).collect()
}

/// Publica un programa propio en un solo archivo (dependiente del marco: no necesita paquetes de red) y lo abre.
#[test]
fn archivo_unico_y_lanzador() {
    let Some(sdk) = comun::sdk() else { return };
    let w = comun::carpeta("unico");
    std::fs::create_dir_all(w.join("a")).unwrap();
    comun::proyecto("basico", "cs", &w.join("a"));
    let rid = if cfg!(target_arch = "aarch64") { "linux-arm64" } else { "linux-x64" };
    let r = comun::dotnet(&sdk).current_dir(w.join("a")).args(["publish", "-c", "Release", "-v", "q", "-r", rid, "--self-contained", "false", "-p:PublishSingleFile=true", "-p:EnableSingleFileAnalyzer=false", "-o"]).arg(w.join("sal")).output().unwrap();
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stdout));
    let inter = w.join("a/obj/Release/net10.0").join(rid);
    let dll = std::fs::read(inter.join("basico.dll")).unwrap();
    let unico = std::fs::read(w.join("sal/basico")).unwrap();
    let v = lev_dotnet::paquete(&unico).expect("no se reconoce el paquete").unwrap();
    let x = v.iter().find(|x| x.0 == "basico.dll").expect("falta la DLL del programa");
    assert!(x.1 == dll, "la DLL extraída no es la que se empaquetó");
    assert!(lev_dotnet::lanzador(&unico).is_none(), "un paquete no es un lanzador");
    assert!(lev_dotnet::decompilar(&unico).unwrap_err().contains("archivo único"));
    // El lanzador corriente, sin código propio.
    let lanza = std::fs::read(inter.join("apphost")).unwrap();
    assert!(lev_dotnet::paquete(&lanza).is_none());
    assert_eq!(lev_dotnet::lanzador(&lanza).as_deref(), Some("basico.dll"));
    assert!(lev_dotnet::decompilar(&lanza).unwrap_err().contains("basico.dll"));
    println!("archivo único: {} archivos; DLL idéntica ({} bytes)", v.len(), dll.len());
}

/// Matriz publicada aparte (Windows, Linux y macOS; con runtime y sin él; con compresión y sin ella). Pide paquetes de
/// red, así que solo corre si `LEVIATHAN_PAQUETES` señala la carpeta; cada subcarpeta trae un ejecutable.
#[test]
fn matriz_de_paquetes() {
    let Some(p) = std::env::var_os("LEVIATHAN_PAQUETES") else { return };
    let (mut unicos, mut lanzadores) = (0, 0);
    let mut iguales: std::collections::BTreeMap<String, Vec<(String, String)>> = Default::default();
    for c in std::fs::read_dir(p).unwrap().flatten() {
        let nombre = c.file_name().to_string_lossy().to_string();
        for f in std::fs::read_dir(c.path()).unwrap().flatten().map(|f| f.path()).filter(|f| matches!(f.file_name().and_then(|n| n.to_str()), Some("Muestra.App" | "Muestra.App.exe"))) {
            let d = std::fs::read(&f).unwrap();
            if let Some(r) = lev_dotnet::paquete(&d) {
                let v = r.unwrap_or_else(|e| panic!("{nombre}: {e}"));
                let dll = &v.iter().find(|x| x.0 == "Muestra.App.dll").unwrap_or_else(|| panic!("{nombre}: falta la DLL")).1;
                let s = lev_dotnet::decompilar(dll).unwrap_or_else(|e| panic!("{nombre}: {e}"));
                assert!(textos(&s).iter().any(|a| a.1.contains("Main(")), "{nombre}: sin punto de entrada");
                // Con compresión y sin ella sale el mismo código (los bytes no: cada publicación tiene su MVID).
                if let Some(base) = nombre.strip_suffix("-scz").or(nombre.strip_suffix("-sc")) {
                    let t: Vec<_> = textos(&s).iter().map(|a| (a.0.to_string(), a.1.to_string())).collect();
                    assert!(*iguales.entry(base.into()).or_insert_with(|| t.clone()) == t, "{nombre}: el código difiere al comprimir");
                }
                unicos += 1;
            } else if lev_dotnet::lanzador(&d).is_some() {
                assert_eq!(lev_dotnet::lanzador(&d).as_deref(), Some("Muestra.App.dll"), "{nombre}");
                lanzadores += 1;
            } else {
                let e = lev_dotnet::decompilar(&d).unwrap_err();
                assert!(e.contains("NativeAOT"), "{nombre}: {e}");
            }
        }
    }
    println!("{unicos} ejecutables de archivo único y {lanzadores} lanzadores");
    assert!(unicos >= 9 && lanzadores >= 3);
}

/// El mismo ensamblado envuelto en Webcil 0.0, tal como lo describe el formato.
pub fn a_webcil(d: &[u8]) -> Vec<u8> {
    let u16_ = |p: usize| u16::from_le_bytes([d[p], d[p + 1]]) as usize;
    let u32_ = |p: usize| u32::from_le_bytes(d[p..p + 4].try_into().unwrap());
    let pe = u32_(0x3C) as usize;
    let (n, opc) = (u16_(pe + 6), pe + 24);
    let dirs = opc + if u16_(opc) == 0x20B { 112 } else { 96 };
    let mut r = b"WbIL".to_vec();
    r.extend([0, 0, 0, 0]);
    r.extend((n as u16).to_le_bytes());
    r.extend([0, 0]);
    for p in [dirs + 14 * 8, dirs + 14 * 8 + 4, dirs + 6 * 8, dirs + 6 * 8 + 4] {
        r.extend(u32_(p).to_le_bytes());
    }
    let (secs, mut pos) = (opc + u16_(pe + 20), 28 + n * 16);
    let mut datos: Vec<u8> = Vec::new();
    for i in 0..n {
        let s = secs + i * 40;
        let (tam, de) = (u32_(s + 16) as usize, u32_(s + 20) as usize);
        for v in [u32_(s + 8), u32_(s + 12), tam as u32, pos as u32] {
            r.extend(v.to_le_bytes());
        }
        datos.extend(&d[de..de + tam]);
        pos += tam;
    }
    r.extend(datos);
    r
}

#[test]
fn webcil_e_il_retirado() {
    let Some(sdk) = comun::sdk() else { return };
    let w = comun::carpeta("formas");
    std::fs::create_dir_all(w.join("a")).unwrap();
    comun::proyecto("moderno", "cs", &w.join("a"));
    comun::compilar(&sdk, &w.join("a"), "Release", &w.join("oa"));
    let d = std::fs::read(w.join("oa/moderno.dll")).unwrap();
    let normal = lev_dotnet::decompilar(&d).unwrap();
    let x = a_webcil(&d);
    std::fs::write(w.join("moderno.webcil"), &x).unwrap();
    let s = lev_dotnet::decompilar(&x).unwrap();
    assert!(s.notas.iter().any(|n| n.contains("Webcil")));
    assert!(textos(&s) == textos(&normal), "Webcil da otro código");
    // Cuerpos rellenos de ceros: todo método con IL tiene que constar como retirado, y sus firmas seguir ahí.
    let m = lev_dotnet::modulo::Modulo::abrir(&d).unwrap();
    let mut x = d.clone();
    let mut cuerpos: Vec<usize> = (1..=m.meta.filas(6)).map(|f| m.meta.celda(6, f, 0)).filter(|r| *r != 0).filter_map(|r| m.pe.posicion(r)).collect();
    cuerpos.sort();
    cuerpos.dedup();
    for p in &cuerpos {
        // Cabecera corta (6 bits de tamaño) o larga (tamaño en los bytes 4 a 8).
        let n = if d[*p] & 3 == 2 { 1 + (d[*p] >> 2) as usize } else { 12 + u32::from_le_bytes(d[*p + 4..*p + 8].try_into().unwrap()) as usize };
        x[*p..*p + n].fill(0);
    }
    let (s, c) = lev_dotnet::decompilar_con_cifras(&x).unwrap();
    assert!(s.notas.iter().any(|n| n.contains("métodos sin cuerpo: el IL se retiró") && n.contains("no se muestran")), "{:?}", s.notas);
    assert!(textos(&s).iter().any(|a| a.1.contains("Main(")));
    println!("Webcil: {} archivos idénticos; IL retirado: {} cuerpos vacíos en {} métodos", textos(&normal).len(), cuerpos.len(), c.metodos);
}

/// Los ensamblados del marco son ReadyToRun: la nota lo dice y el IL sigue dentro.
#[test]
fn ready_to_run() {
    let Some(sdk) = comun::sdk() else { return };
    let v = comun::ensamblados(&sdk.join("shared/Microsoft.NETCore.App"));
    let p = v.iter().find(|p| p.ends_with("System.Linq.dll")).unwrap();
    let (s, c) = lev_dotnet::decompilar_con_cifras(&std::fs::read(p).unwrap()).unwrap();
    assert!(s.notas.iter().any(|n| n.contains("ReadyToRun")), "{:?}", s.notas);
    assert!(c.metodos > 1000 && c.fallidos == 0, "{c:?}");
    // Un ensamblado de referencia, en cambio, no trae código.
    let refs = comun::ensamblados(&sdk.join("packs/Microsoft.NETCore.App.Ref"));
    if let Some(p) = refs.iter().find(|p| p.ends_with("System.Linq.dll")) {
        let s = lev_dotnet::decompilar(&std::fs::read(p).unwrap()).unwrap();
        assert!(s.notas.iter().any(|n| n.contains("ensamblado de referencia")), "{:?}", s.notas);
    }
}
