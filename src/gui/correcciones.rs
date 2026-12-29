//! Lo que el analista corrige desde la ventana: se guarda con el análisis y se repite solo lo que depende de ello, en
//! segundo plano y sin mover lo que tiene delante.
use super::datos::{clave, Objetivo, Vista};
use super::{App, Dialogo};
use crate::bruto::Bruto;
use crate::correcciones::{definicion, prototipo, Correcciones};
use crate::modelo::Programa;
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
}
/// Dónde estaba el analista cuando se cambian los documentos por otros nuevos.
pub(super) struct Sitio {
    doc: PathBuf,
    archivo: Option<PathBuf>,
    linea: Option<usize>,
    instr: Option<u64>,
    palabra: Option<String>,
}

impl App {
    fn origen(&self) -> Option<Origen> {
        self.origenes.get(&self.vista()?.doc.dir).cloned()
    }
    /// Guarda una corrección del programa que se ve y repite lo afectado. `de` es la función en la que se hizo.
    fn corregir(&mut self, de: u64, cambia: impl FnOnce(&mut Correcciones, &Programa) -> Result<(), String>, ctx: &egui::Context) -> Result<(), String> {
        let o = self.origen().ok_or("Este programa no tiene un análisis guardado: vuelve a abrirlo.")?;
        let p = self.vista().and_then(|v| v.programa()).ok_or("Esto no es un programa nativo.")?;
        persistencia::corregir(&o.salida, |c| cambia(c, p))?;
        self.repetir(o.ruta, o.bruto, Some(de), ctx);
        Ok(())
    }
    pub(super) fn renombrar(&mut self, o: &Objetivo, nuevo: &str, ctx: &egui::Context) -> Result<(), String> {
        let nuevo = nuevo.trim().to_string();
        let de = self.funcion.and_then(|f| Some(self.vista()?.programa()?.funciones.get(f)?.dir)).unwrap_or(0);
        match o {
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
                None => return self.elegir_doc(i),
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
