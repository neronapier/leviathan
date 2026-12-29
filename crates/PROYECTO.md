# `lev-proyecto`: analizador semántico y reconstructor de proyectos

Fase posterior a la decompilación. Recibe lo recuperado de uno o varios archivos y lo ordena,
interpreta y relaciona hasta formar un proyecto. Sigue las reglas de `ESPECIFICACION.md`
(Rust puro, determinista, entrada hostil, rayon, sin `unsafe`, sin herramientas externas).

## Entrada
Un modelo propio y neutral (`Material`), que no depende de `lev-nucleo`: unidades (binario o archivo
fuente), funciones (id, dirección, nombre y si es real o inventado, texto, parámetros, retorno,
llamadas, datos leídos/escritos, cadenas, constantes, accesos `base + desplazamiento` con ancho y
signo), datos globales, importaciones, secciones, recursos, y para lenguajes gestionados los
archivos (`lev_comun::Archivo`). La aplicación convertirá la salida de cada motor a este modelo.

## Etapas
1. **Relacionar**: grafo de llamadas y de datos, componentes fuertes, funciones de entrada,
   código inalcanzable, dependencias entre unidades (importaciones/exportaciones, clases).
2. **Separar**: código propio frente a arranque, bibliotecas y código generado por el compilador.
3. **Ordenar**: módulos por evidencia (símbolos, rutas en cadenas, DWARF/PDB si hay, vecindad de
   direcciones, datos compartidos, llamadas). Agrupación determinista.
4. **Interpretar**: propósito de cada función por evidencia (importaciones, cadenas, constantes
   conocidas de algoritmos, forma), nombres propuestos, estructuras a partir de los accesos que
   comparten base entre funciones, tablas virtuales y clases, enumeraciones, constantes con nombre.
5. **Reconstruir**: árbol del proyecto (fuentes, cabeceras sin ciclos, tipos comunes, recursos,
   archivo de compilación según el lenguaje) y un `INFORME.md`.

## Regla de honradez
- Toda conclusión lleva `Evidencia` (qué dato la apoya y dónde) y `Certeza`:
  `Hecho` (está en el binario), `Deducido` (se sigue de hechos) o `Propuesto` (indicio).
- Un nombre propuesto nunca sustituye en silencio al original: se guarda la correspondencia.
- Reordenar o renombrar no cambia el significado del código: renombrar respeta literales, ámbitos y
  colisiones, y ninguna función se pierde ni se repite (se comprueba).
- La IA local, que llegará al final, solo podrá añadir conclusiones `Propuesto`.

## Medición
Con programas compilados desde fuente conocida: módulos recuperados frente a los reales (índice de
Rand ajustado), campos de estructuras y funciones de biblioteca (precisión y exhaustividad),
proyecto generado que compila. Comparar con una línea base trivial (orden de direcciones).
