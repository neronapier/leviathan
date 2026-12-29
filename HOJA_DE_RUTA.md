# Hoja de ruta de Leviathan
Aprobada completa por el autor de la tesis el 2026-12-28. Todo en Rust; las herramientas externas solo sirven para probar.
Una casilla se marca cuando está integrada en la aplicación y probada, no cuando está escrita.

## 1. Núcleo e integración
- [x] Corregir las 4 funciones distintas del programa de prueba en Rust
- [x] Conectar los motores nuevos (`crates/`) a la aplicación y retirar los antiguos
- [x] Verificador dentro de la aplicación

## 2. Plataformas principales
- [x] Windows (PE, convenio de llamada de 64 bits)
- [x] ARM64: Linux, macOS y Windows
- [x] x86-32 (Linux y Windows). Limitación: las funciones con x87 aún salen sin C
- [x] Mach-O (x86-64 y ARM64)
- [x] Reconstructor de proyectos (`crates/PROYECTO.md`), con vista propia. 20 de 24 programas recompilados dan la misma salida; agrupar funciones en módulos sigue siendo aproximado (ARI 0,58)

## 3. Ampliación de formatos
- [x] Gestor de motores: interfaz común en Rust, registro (`src/motores.rs`) y elección por contenido
- [x] Plugins de terceros sin recompilar Leviathan: WASM aislado (`plugins/LEEME.md`, `crates/lev-plugins`), con kit y ejemplo
- [x] Recursos (`crates/lev-recursos`): imágenes, audio, vídeo, fuentes, mallas, sombreadores, bases de datos
- [x] WASM, a C
- [ ] Lua
- [ ] JavaScript (`crates/lev-js`): conectado; minificado, webpack, browserify, esbuild y mapas de fuentes. Falta el bytecode de V8 y Hermes
- [x] COFF, bibliotecas estáticas y código máquina sin formato (`--bruto`, o «Abrir código sin formato…»)
- [x] Exportación: C, proyecto completo, conclusiones y funciones en JSON, evidencia en CSV y grafo de llamadas en DOT

## 4. Videojuegos
- [x] Unity (Mono e IL2CPP), en carpeta, APK o ZIP. Limitación: mallas, sombreadores y materiales solo en catálogo
- [x] Godot 3 y 4
- [x] Ren'Py 7 y 8
- [ ] Después: Unreal, GameMaker, RPG Maker, Cocos2d, Source, CryEngine

## 5. Final
- [ ] Arquitecturas: ARM32, RISC-V y MIPS traducidas y probadas, falta conectarlas; quedan PowerPC, SPARC y m68k
- [ ] IA local, lo último; solo añade conclusiones `Propuesto`

## Decisiones
- Cada familia tiene su propia representación intermedia; se unen en los grafos semántico y de proyecto.
- La salida va en el lenguaje original si se conserva (Java, C#, Python…). En código nativo, C; C++ o Rust solo donde haya pruebas.
