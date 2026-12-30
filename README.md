<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logotipo-oscuro.png">
    <img src="docs/logotipo-claro.png" alt="Leviathan" width="420">
  </picture>
</p>

Leviathan es un decompilador escrito en Rust. Recupera código legible de programas compilados y, en el código máquina,
**comprueba el C que genera** contra el programa original y dice cuánta evidencia tiene de cada función.

Autor: **Jordan Borda**.

## Qué abre

| Entrada | Salida |
|---|---|
| Ejecutables PE, ELF y Mach-O | C, con verificación por función |
| .NET | C# |
| Java y Android (DEX) | Java |
| Python 3.8 a 3.14 | Python |
| Lua 5.1 a 5.5 y LuaJIT | Lua |
| WebAssembly | C |
| Hermes, caché de V8 y JavaScript minificado | JavaScript |
| Juegos de Unreal, Unity, Godot, Cocos y otros | Código, texturas, sonidos y modelos, según el motor |
| Mapas y archivos MPQ de Warcraft III | Su contenido; las texturas BLP, en PNG |
| Instaladores, paquetes e imágenes de disco | Su contenido, analizado |

También abre archivos cifrados ZIP, 7-Zip, `openssl enc` y contenedores de Unreal, Godot y Cocos **si das tu clave**. No
busca, deduce ni prueba claves.

## Niveles de evidencia

| Nivel | Significado |
|---|---|
| N3 | Equivalencia demostrada |
| N2 | Se comporta igual en todas las entradas probadas |
| N1 | Hay C, pero sin evidencia suficiente |
| N0 | No se pudo generar C |
| Incorrecta | Se encontró una entrada con la que no coincide |

La verificación es solo para código máquina. En los demás lenguajes el resultado no se verifica.

## Compilar

Hace falta Rust estable reciente (probado con 1.100). Mejor en una ruta sin espacios: con ellos falla la compilación de
Unicorn, que solo usan las pruebas.

```sh
cargo build --release
./target/release/leviathan                                  # abre la ventana
./target/release/leviathan identificar programa.exe
./target/release/leviathan decompilar programa.exe -o salida
```

La edición libre deja fuera las partes de licencia dudosa: `cargo build --release --features libre`.
Los instalables se generan con `cargo run --release --manifest-path xtask/Cargo.toml -- todo`.

## Límites conocidos

- En x86 de 32 bits todavía puede salir alguna función incorrecta sin aviso.
- No reconoce las funciones de biblioteca de los programas enlazados estáticamente.
- Los programas comprimidos o protegidos se reconocen, pero no se abren.
- De Unreal no salen las animaciones.
- No se ha probado en equipos reales con Windows, macOS ni ARM64.

Úsalo solo con programas que tengas derecho a analizar.

## Licencia y autoría

Copyright 2026 Jordan Borda. Se publica con la [licencia Apache 2.0](LICENSE): puedes usarlo, modificarlo y distribuirlo,
pero al redistribuirlo **debes conservar el aviso de autoría** del archivo [NOTICE](NOTICE). Para citarlo, usa
[CITATION.cff](CITATION.cff).

Los datos y bibliotecas de terceros conservan su licencia. Algunas partes tienen un origen o una licencia sin aclarar:
están en [LICENCIAS-normal.txt](xtask/datos/LICENCIAS-normal.txt), apartado «Lo que está en duda».
