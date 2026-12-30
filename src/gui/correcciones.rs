//! Lo que el analista corrige desde la ventana: se guarda con el análisis y se repite solo lo que depende de ello, en
//! segundo plano y sin mover lo que tiene delante.
use super::datos::{clave, Objetivo, Vista};
use super::{App, Dialogo};
use crate::bruto::Bruto;
use crate::correcciones::{definicion, prototipo, Correcciones};
use crate::modelo::Programa;
use crate::analisis::Contenido;
use crate::persistencia;
use eframe::egui;
use std::path::PathBuf;

/// De dónde salió un programa abierto: hace falta para repetir su análisis.
#[derive(Clone)]
pub struct Origen {
    pub ruta: PathBuf,
    pub bruto: Option<Bruto>,
    /// Carpeta del análisis entero, con todos sus programas.
    pub salida: PathBuf,
    /// Tiene partes cifradas que no se han abierto.
    pub cerrado: bool,
}
/// Dónde estaba el analista cuando se cambian los documentos por otros nuevos.
pub(super) struct Sitio {
    doc: PathBuf,
    archivo: Option<PathBuf>,
    linea: Option<usize>,
    instr: Option<u64>,
    palabra: Option<String>,
}

/// Un nombre pedido en un programa que no es nativo: si se puede poner solo se sabe al volver a escribirlo.
pub(super) struct Puesto {
    salida: PathBuf,
    huella: String,
    id: String,
    que: String,
    antes: Option<String>,
    nuevo: String,
    /// El archivo en que se estaba ya no se llama así.
    fuera: bool,
}
/// La identidad en su programa, sin el nombre de este.
fn sin_programa(id: &str) -> &str {
    let b = id.as_bytes();
    if b.get(1) == Some(&b'@') { return id }
    id.char_indices().find(|(k, c)| *c == '#' && b.get(k + 2) == Some(&b'@')).map_or(id, |(k, _)| &id[k + 1..])
}

impl App {
    /// Lo elegido en un archivo de código recuperado: antes una variable de la función en que está que algo del programa.
    pub(super) fn pedir_nombre_gestionado(&mut self) {
        let Some(w) = self.palabra.clone() else {
            self.error = Some("Elige antes el nombre que quieres cambiar: pulsa en él, o llega con las flechas.".into());
            return;
        };
        match self.gestionado(&w) {
            Ok(objetivo) => self.preguntar(Dialogo::Renombrar { objetivo, texto: w, error: None }),
            Err(e) => self.error = Some(e),
        }
    }
    fn gestionado(&self, w: &str) -> Result<Objetivo, String> {
        use lev_comun::grafo::{Clase, NADA};
        let nada = || format!("«{w}» no es una clase, una función, un campo ni una variable de este programa.");
        let v = self.vista().ok_or_else(nada)?;
        let (_, g, programa) = self.grafo().ok_or("Este programa no se ha podido relacionar: vuelve a abrirlo.")?;
        if let (Contenido::Fuentes(s), Some(k), Some(l), Some(p)) = (&v.doc.contenido, self.archivo, self.linea, programa) {
            let ruta = v.archivos.get(k).cloned().unwrap_or_default();
            let suya = ruta.strip_prefix(v.doc.dir.join("fuentes")).unwrap_or(&ruta).to_string_lossy().replace('\\', "/");
            if let Some(a) = g.en(p, &format!("a@{suya}")) {
                let vs = crate::motores::variables(&suya, &super::datos::leer_texto(&ruta), g.nodos.iter().filter(|n| n.archivo == a));
                if let Some(x) = vs.iter().find(|x| x.nombre == w && x.lineas.contains(&(l as u32 + 1))) && let Some((f, _)) = lev_comun::grafo::renombrar::de_local(&x.id) {
                    let (c, _) = self.origenes.get(&v.doc.dir).map(|o| Correcciones::cargar(&o.salida)).unwrap_or_default();
                    let en = g.en(p, f).map_or(f, |n| &g.nodos[n as usize].nombre);
                    return Ok(Objetivo::Gestionado { dir: v.doc.dir.clone(), id: c.id_variable(&s.huella, f, w), que: format!("Variable de {en}") });
                }
            }
        }
        let n = self.nodo_de_palabra(w).or_else(|| ["get_", "set_", "add_"].iter().find_map(|p| self.nodo_de_palabra(&format!("{p}{w}")))).ok_or_else(nada)?.nodo;
        let x = &g.nodos[n as usize];
        match x.clase {
            Clase::Clase | Clase::Tipo | Clase::Funcion | Clase::Campo | Clase::Dato => {}
            Clase::Importacion => return Err(format!("«{w}» es de fuera del programa: su nombre lo decide quien lo hizo.")),
            c => return Err(format!("«{w}» es {}: se cambia el nombre de clases, funciones, campos y variables.", c.texto().to_lowercase())),
        }
        // Desde el proyecto, el programa en que se define.
        let doc = self.vistas.iter().find_map(|v| if let Contenido::Proyecto { programas, .. } = &v.doc.contenido { programas.get(v.programas.iter().position(|p| *p == x.programa)?).cloned() } else { None }).ok_or_else(nada)?;
        if !self.vistas.iter().any(|v| v.doc.dir == doc && matches!(v.doc.contenido, Contenido::Fuentes(_))) || x.programa == NADA { return Err("Eso es de un programa nativo: ábrelo en él y cámbialo allí.".into()) }
        Ok(Objetivo::Gestionado { dir: doc, id: sin_programa(&x.id).into(), que: format!("{} {}", x.clase.texto(), x.nombre) })
    }
    fn poner_nombre(&mut self, dir: &std::path::Path, id: &str, que: &str, nuevo: &str, ctx: &egui::Context) -> Result<(), String> {
        let o = self.origenes.get(dir).cloned().ok_or("Este programa no tiene un análisis guardado: vuelve a abrirlo.")?;
        let huella = self.vistas.iter().find_map(|v| match &v.doc.contenido { Contenido::Fuentes(s) if v.doc.dir == dir => Some(s.huella.clone()), _ => None }).ok_or("Este programa ya no está abierto.")?;
        let mut antes = None;
        persistencia::corregir(&o.salida, |c| {
            antes = c.gestionados.get(&huella).and_then(|m| m.get(id)).cloned();
            c.nombrar_gestionado(&huella, id, nuevo)
        })?;
        self.puestos.push(Puesto { salida: o.salida, huella, id: id.into(), que: que.into(), antes, nuevo: nuevo.into(), fuera: false });
        self.repetir(o.ruta, o.bruto, Some(0), None, ctx);
        Ok(())
    }
    /// Ya se ha vuelto a escribir el programa: se dice qué nombre no se ha podido poner, y se deja como estaba.
    pub(super) fn nombres_puestos(&mut self, ctx: &egui::Context) {
        let mut otra = None;
        for p in std::mem::take(&mut self.puestos).into_iter().rev() {
            let motivo = self.vistas.iter().find_map(|v| match &v.doc.contenido { Contenido::Fuentes(s) if s.huella == p.huella => s.rechazos.iter().find(|r| r.0 == p.id).map(|r| r.1.clone()), _ => None });
            let Some(m) = motivo else {
                if p.id.starts_with("v@") { if !p.nuevo.is_empty() { self.palabra = Some(p.nuevo) } }
                else if let Some((n, nombre)) = self.grafo().and_then(|(_, g, _)| g.nodos.iter().position(|n| n.id == p.id).map(|k| (k as u32, g.nodos[k].nombre.clone()))) {
                    // Si el archivo se llamaba como la clase, ahora está en otro.
                    if p.fuera { self.ir_a_nodo(n) }
                    self.palabra = nombre.rsplit(['.', ':']).next().map(String::from);
                    self.seguir();
                }
                continue;
            };
            self.error = Some(format!("{} no se puede llamar «{}»: {m}.", p.que, p.nuevo));
            self.deshacer(&p);
            // Tenía otro nombre puesto: vuelve.
            if p.antes.is_some() { otra = self.origenes.values().find(|o| o.salida == p.salida).cloned() }
        }
        if let Some(o) = otra {
            let e = self.error.take();
            self.repetir(o.ruta, o.bruto, Some(0), None, ctx);
            self.error = e;
        }
    }
    fn deshacer(&mut self, p: &Puesto) {
        if let Err(e) = persistencia::corregir(&p.salida, |c| c.nombrar_gestionado(&p.huella, &p.id, p.antes.as_deref().unwrap_or(""))) { self.consola.push((true, e)) }
    }
    /// No se ha llegado a escribir nada: los nombres pedidos no se quedan a medias.
    pub(super) fn quitar_puestos(&mut self) {
        for p in std::mem::take(&mut self.puestos).iter().rev() { self.deshacer(p) }
    }
    /// Al cambiar una clase de nombre puede cambiar su archivo: el historial sigue llevando a él.
    pub(super) fn recolocar(&mut self, doc: usize, nuevos: &[PathBuf]) {
        let viejos = &self.vistas[doc].archivos;
        if viejos == nuevos { return }
        let (faltan, sobran): (Vec<_>, Vec<_>) = (viejos.iter().filter(|x| !nuevos.contains(x)).collect(), nuevos.iter().filter(|x| !viejos.contains(x)).collect());
        let ahora: Vec<Option<usize>> = viejos.iter().map(|x| {
            let x = if let ([f], [s]) = (&faltan[..], &sobran[..]) && *f == x { s } else { x };
            nuevos.iter().position(|y| y == x)
        }).collect();
        for l in &mut self.historial { if let (true, super::Donde::Archivo(k, _)) = (l.doc == doc, &mut l.donde) { *k = ahora.get(*k).copied().flatten().unwrap_or(0) } }
    }
    fn origen(&self) -> Option<Origen> {
        self.origenes.get(&self.vista()?.doc.dir).cloned()
    }
    /// Guarda una corrección del programa que se ve y repite lo afectado. `de` es la función en la que se hizo.
    fn corregir(&mut self, de: u64, cambia: impl FnOnce(&mut Correcciones, &Programa) -> Result<(), String>, ctx: &egui::Context) -> Result<(), String> {
        let o = self.origen().ok_or("Este programa no tiene un análisis guardado: vuelve a abrirlo.")?;
        let p = self.vista().and_then(|v| v.programa()).ok_or("Esto no es un programa nativo.")?;
        persistencia::corregir(&o.salida, |c| cambia(c, p))?;
        self.repetir(o.ruta, o.bruto, Some(de), None, ctx);
        Ok(())
    }
    pub(super) fn renombrar(&mut self, o: &Objetivo, nuevo: &str, ctx: &egui::Context) -> Result<(), String> {
        let nuevo = nuevo.trim().to_string();
        let de = self.funcion.and_then(|f| Some(self.vista()?.programa()?.funciones.get(f)?.dir)).unwrap_or(0);
        match o {
            Objetivo::Gestionado { dir, id, que } => return self.poner_nombre(dir, id, que, &nuevo, ctx),
            Objetivo::Tipo(t) => return self.corregir(de, |c, p| c.nombrar_tipo(p, t, None, &nuevo), ctx),
            Objetivo::Campo(t, d) => return self.corregir(de, |c, p| c.nombrar_tipo(p, t, Some(*d), &nuevo), ctx),
            _ => {}
        }
        let Objetivo::Simbolo(d) = *o else { return self.vistas[self.doc].renombrar(o, &nuevo) };
        let p = self.vista().and_then(|v| v.programa());
        let (funcion, dato) = p.map_or((false, false), |p| (p.funciones.iter().any(|f| f.dir == d && f.id != "main"), p.globales.iter().any(|g| g.dir == d)));
        // Lo que no se puede cambiar en el programa (`main`, lo importado) se ve renombrado, como una anotación.
        if self.origen().is_none() || !(funcion || dato) {
            return self.vistas[self.doc].renombrar(o, &nuevo);
        }
        self.vistas[self.doc].comprobar_nombre(d, &nuevo)?;
        self.corregir(de, |c, p| if funcion { c.nombrar(p, d, &nuevo) } else { c.nombrar_dato(p, d, &nuevo) }, ctx)?;
        // Se ve ya: el resto llega cuando termine de repetirse.
        self.vistas[self.doc].adelantar(d, &nuevo)
    }
    pub(super) fn firmar(&mut self, d: u64, texto: &str, ctx: &egui::Context) -> Result<(), String> {
        self.corregir(d, |c, p| c.firmar(p, d, texto), ctx)
    }
    /// Función desde la que se corrige: a ella se vuelve y en ella se dice lo que no se ha podido aplicar.
    fn desde(&self) -> u64 {
        self.funcion.and_then(|f| Some(self.vista()?.programa()?.funciones.get(f)?.dir)).unwrap_or(0)
    }
    pub(super) fn tipar(&mut self, d: u64, texto: &str, ctx: &egui::Context) -> Result<(), String> {
        self.corregir(self.desde(), |c, p| c.tipar_dato(p, d, texto.trim()), ctx)
    }
    pub(super) fn definir(&mut self, texto: &str, ctx: &egui::Context) -> Result<(), String> {
        self.corregir(self.desde(), |c, p| c.definir(p, texto).map(|_| ()), ctx)
    }
    pub(super) fn quitar(&mut self, nombre: &str, ctx: &egui::Context) -> Result<(), String> {
        self.corregir(self.desde(), |c, p| c.quitar_estructura(p, nombre), ctx)
    }
    /// ¿La ha definido el usuario?
    pub(super) fn es_propia(&self, nombre: &str) -> bool {
        self.vista().and_then(|v| v.programa()).is_some_and(|p| p.tipos.iter().any(|t| t.nombre == nombre && matches!(t.clase, lev_proyecto::ClaseTipo::Propia { .. })))
    }
    /// Con una estructura elegida, se cambia esa.
    pub(super) fn pedir_estructura(&mut self) {
        let Some(p) = self.vista().and_then(|v| v.programa()) else { return };
        let t = self.palabra.as_ref().and_then(|w| p.tipos.iter().find(|t| t.nombre == *w));
        let texto = t.map_or_else(|| "struct nueva {\n    uint64_t campo;\n}".into(), |t| definicion(t, &p.tipos));
        let antes = t.map(|t| t.nombre.clone());
        self.preguntar(Dialogo::Estructura { antes, texto, error: None });
    }
    pub(super) fn pedir_firma(&mut self) {
        let Some(p) = self.vista().and_then(|v| v.programa()) else { return };
        // Con un dato elegido, lo que se cambia es su tipo.
        if let Some(g) = self.palabra.as_ref().and_then(|w| p.globales.iter().find(|g| g.nombre == *w)) {
            let (dir, texto) = (g.dir, String::new());
            return self.preguntar(Dialogo::Dato { dir, texto, error: None });
        }
        let Some(f) = self.funcion.and_then(|f| p.funciones.get(f)) else {
            self.error = Some("Elige primero una función.".into());
            return;
        };
        if let Some(e) = &p.sin_firmas {
            self.error = Some(e.clone());
            return;
        }
        let texto = prototipo(f).map_or_else(|| format!("void {}(void)", f.id), String::from);
        self.preguntar(Dialogo::Firma { dir: f.dir, texto, error: None });
    }

    pub(super) fn sitio(&self) -> Option<Sitio> {
        let v = self.vista()?;
        Some(Sitio { doc: v.doc.dir.clone(), archivo: self.archivo.and_then(|k| v.archivos.get(k).cloned()), linea: self.linea, instr: self.instr, palabra: self.palabra.clone() })
    }
    /// Vuelve a donde estaba. Una corrección no añade ni quita funciones: la elegida y el historial siguen valiendo.
    pub(super) fn volver(&mut self, s: Sitio) {
        let Some(i) = self.vistas.iter().position(|v| v.doc.dir == s.doc) else { return };
        self.doc = i;
        self.filtrados = Default::default();
        self.hallazgos = None;
        if let Some(a) = s.archivo {
            match self.vistas[i].archivos.iter().position(|x| *x == a) {
                Some(k) => self.abrir_archivo(k),
                None => { self.puestos.iter_mut().for_each(|p| p.fuera = true); return self.elegir_doc(i) }
            }
        } else if self.vistas[i].programa().is_some_and(|p| self.funcion.is_some_and(|f| f < p.funciones.len())) {
            self.refrescar();
        } else {
            return self.elegir_doc(i);
        }
        let n = self.abierta.as_ref().map_or(0, |a| a.lineas.len());
        (self.linea, self.instr, self.palabra, self.ir_linea) = (s.linea.filter(|l| *l < n), s.instr, s.palabra, None);
    }
    /// Lo que no se ha podido aplicar de una corrección se dice donde se vea.
    pub(super) fn contar(&mut self, de: u64) {
        let v = self.vista();
        let quejas = v.and_then(|v| v.informe(*v.por_dir.get(&de)?)).map(|i| i.correcciones.iter().filter(|c| c.contains("no se aplica")).cloned().collect::<Vec<_>>().join("; "));
        if let Some(q) = quejas.filter(|q| !q.is_empty()) {
            self.error = Some(format!("En {}, {q}.", clave(de)));
        }
    }
}
/// Pasa a los documentos nuevos lo que solo vivía en la ventana. `sigue`: aún queda una repetición por hacer.
pub(super) fn heredar(nueva: &mut Vista, vieja: &Vista, sigue: bool) {
    for (d, n) in vieja.adelantados() {
        let p = nueva.programa();
        let puesto = p.is_some_and(|p| p.funciones.iter().map(|f| (f.dir, &f.id)).chain(p.globales.iter().map(|g| (g.dir, &g.nombre))).any(|(x, id)| x == *d && id.starts_with(n.as_str())));
        // El programa no lo admite (lo exporta, por ejemplo): queda como anotación.
        if !puesto { let _ = if sigue { nueva.adelantar(*d, n) } else { nueva.anotar_nombre(*d, n) }; }
    }
}
