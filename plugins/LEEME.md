# Plugins de Leviathan

Un plugin añade un formato sin recompilar Leviathan. Es un módulo de WebAssembly: no puede leer archivos, usar la red
ni ver nada más que los bytes que recibe. Se puede escribir en cualquier lenguaje que compile a WebAssembly.

## Instalar
Copia el `.wasm` en la carpeta de plugins y vuelve a abrir Leviathan. `leviathan motores` muestra esa carpeta, los
plugins cargados y los rechazados, con el motivo. La variable `LEVIATHAN_PLUGINS` indica otra carpeta.

Los formatos que Leviathan ya conoce tienen prioridad: un plugin solo ve lo que nadie más reconoce.

## Escribir uno en Rust
`kit` resuelve la interfaz y `pico8` es un ejemplo completo:

    rustup target add wasm32-unknown-unknown
    cargo build --release --target wasm32-unknown-unknown

## Interfaz, versión 1
El módulo no importa nada y exporta `memory` y estas funciones:

| Función | Qué hace |
|---|---|
| `lev_interfaz() -> i32` | Devuelve 1 |
| `lev_ficha() -> i64` | JSON con `nombre`, `lenguaje`, `compilador`, `salida` y `formatos` (lista) |
| `lev_reservar(n: i32) -> i32` | Zona libre de `n` bytes |
| `lev_reconocer(p: i32, n: i32, total: i64) -> i32` | Recibe los primeros 64 KiB. Devuelve 0, o la posición en `formatos` más 1 |
| `lev_decompilar(p: i32, n: i32) -> i64` | Recibe el archivo entero. JSON con `archivos` (`ruta`, `texto`) y `notas`, o con `error` |

Los `i64` que devuelven texto llevan la dirección en los 32 bits altos y la longitud en los bajos.

Límites: 2 GiB de memoria, 20 millones de pasos para reconocer y 20.000 millones para decompilar. Cada llamada
empieza con el módulo recién cargado. Las rutas deben ser relativas y no llevar «..».
