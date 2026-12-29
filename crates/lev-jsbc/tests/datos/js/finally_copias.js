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

// Aquí la copia normal escribe `c` solo en una rama del `finally`.
var h;
function rama(a, b, c) {
  if (b) {
    try {
      if (anota(1, b)) {
      } else if (++a) {
      } else {
        h = 1;
        c = anota(2, 5);
      }
    } finally {
      anota(67, (c ||= ++a));
    }
  }
  if (anota(1, 1) < (a || 8)) {
    anota(3, a);
  } else if (c) {
    anota(4, c);
  }
  return 0;
}
rama(1, 3, 5);
rama(1, 3, 0);
rama(-1, 0, 0);
