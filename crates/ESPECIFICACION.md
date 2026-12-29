# Motores de Leviathan: reglas comunes

Leviathan es un decompilador para una tesis doctoral, escrito **por completo en Rust**. No usa ni llama a Ghidra,
Vineflower, jadx, ILSpy, pycdc, 7z, clang, Unicorn ni ningún otro programa o biblioteca que no sea Rust.

Cada motor es un crate propio en `crates/<nombre>/` con una función pública sin efectos externos:

    pub fn decompilar(bytes: &[u8]) -> Result<lev_comun::Salida, String>

- **Solo Rust**: dependencias de crates.io escritas en Rust, mantenidas y con licencia permisiva; ninguna que compile C/C++.
  Leer un formato con un crate existente está bien; el decompilador (flujo, estructuras, expresiones, tipos) es propio.
  No copies código de otros decompiladores.
- **Exactitud antes que belleza.** Una traducción nunca puede cambiar el significado. Lo que no se sepa estructurar o traducir
  se muestra como desensamblado comentado dentro de su función, y se anota en `notas`. Nunca se inventa ni se omite en silencio.
- **Entradas hostiles**: sin `panic`, sin recursión ilimitada, sin reservar memoria según tamaños no comprobados, sin bucles
  infinitos. Un método que falla no impide recuperar los demás. `#![forbid(unsafe_code)]`.
- **Rápido**: métodos y clases en paralelo con `rayon`; salida determinista (dos ejecuciones, mismo resultado byte a byte).
- **Forma moderna**: recupera la sintaxis actual del lenguaje, no una transcripción de instrucciones.
- **Pruebas**: (1) ida y vuelta siempre que haya compilador disponible: fuente → compilar → decompilar → recompilar → misma salida
  al ejecutar programas de prueba propios; (2) corpus real, midiendo métodos recuperados, fallidos y tiempo; (3) entradas
  truncadas y mutadas al azar sin `panic`. Los compiladores externos se usan solo en pruebas, nunca en el programa.
  Puedes comparar con otras herramientas como referencia, pero no como dependencia.
- Código, comentarios y mensajes en español, concisos. Datos de prueba ficticios, sin nombres reales.
- Trabaja solo en la carpeta de tu crate. No toques el `Cargo.toml` raíz ni `src/`.
- Compila con `CARGO_TARGET_DIR=~/.cache/lev-<nombre> CARGO_BUILD_JOBS=4`. El usuario está usando el equipo: ejecuta lo pesado con `nice -n 10`.
- Sin sudo ni paquetes del sistema. Muestras y descargas en una carpeta nueva bajo
  `/tmp/claude-1000/s/752114041364/scratchpad/muestras-<nombre>/`. No ejecutes binarios ajenos.
- Scripts de comprobación en torno a un minuto; las independientes, en paralelo. Nunca debilites una prueba para que pase.
- No hagas commit: la integración la hace el agente principal.

Informe final, breve: qué construcciones se recuperan, cifras reales de las tres clases de prueba, y qué falta o falla.
