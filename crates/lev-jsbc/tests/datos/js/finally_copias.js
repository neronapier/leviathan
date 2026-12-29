// `finally` cuya copia normal guarda el resultado en un temporal antes de copiarlo (lo descubrió el generador).
var modo = 1;
function anota(a, b) { print(a, b); return b; }
function igual(x) { return x; }
function lee(x, y = 1) { return modo; }
function cuenta(total = 4) {
  let marca = 1;
  if (lee(1)) {
    try {
      total = anota(48, 1);
    } catch (e) {
    } finally {
      switch (1) {
        default:
          anota(74, igual(total++));
      }
    }
  } else if (1 != 1) {
  } else if (--total < 1) {
    function* nunca() { total = 1; }
  } else if (1) {
    modo = (--total || --total) % 6;
  }
  return [10 >= (9 && total), total, marca];
}
print(String(cuenta(1)));
modo = 0;
print(String(cuenta()), modo);
print(String(cuenta(2)), modo);
