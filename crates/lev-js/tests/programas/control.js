// Flujo de control, orden de evaluación y valores raros.
const salida = [];
function anota(x) { salida.push(String(x)); return x; }
function clasifica(n) {
  if (n === undefined) { anota("nada"); return void anota("indefinido"); }
  if (n < 0) { anota("negativo"); return -1; } else if (n === 0) { anota("cero"); return 0; } else { anota("positivo"); }
  return n > 100 ? (anota("grande"), "G") : n > 10 ? "M" : (anota("chico"), "P");
}
[undefined, -5, 0, 7, 50, 500, NaN].forEach((n) => anota(clasifica(n)));
function busca(m, v) {
  fuera: for (let i = 0; i < m.length; i++) {
    for (let j = 0; ; j++) {
      if (j >= m[i].length) continue fuera;
      if (m[i][j] === v) { anota(i + "," + j); break fuera; }
    }
  }
}
busca([[1, 2], [3, 4], [5]], 4);
busca([[1], []], 9);
let k = 0;
for (anota("a"), anota("b"); k < 3; k++) if (k === 1) anota("uno"); else anota("otro");
for (;;) { if (k-- <= 0) break; anota(k); }
do anota(k), k++; while (k < 2);
function lanza(x) { if (!x) throw anota("lanza"), new TypeError("vacío"); return x; }
try { lanza(0); } catch (e) { anota(e.message + e.name); } finally { anota("fin"); }
switch (anota("disc"), 3) { case 1: anota(1); case 3: anota(3); case 4: anota(4); break; default: anota("d"); }
const nan = NaN;
if (!(nan < 1)) anota("no menor");
if (!(nan >= 1)) anota("no mayor");
anota(1 / 0); anota(-1 / 0); anota(typeof undefined); anota(!0); anota(void 0 === undefined);
const vacio = null; vacio && anota("no sale"); vacio || anota("sale"); vacio ?? anota("nulo");
var a1 = (anota("x"), 1), b1 = (anota("y"), a1 + 1), c1 = [a1, b1];
anota(c1);
(function () { "use strict"; anota(this === undefined); })();
(function () { anota(typeof this); })();
function sombra(undefined) { return undefined === 5; }
anota(sombra(5));
const f = function () {}; const g = () => 1; class C {} ; const D = class {}; const h = (0, function () {});
anota([f.name, g.name, C.name, D.name, h.name].join("|"));
let orden = []; const p = { get a() { orden.push("a"); return 1; }, valueOf() { orden.push("v"); return 2; } };
anota(3 > p); anota(5 <= p); anota(p.a == 1); anota(orden);
if (anota("t1"), k) anota("k"); else anota("nok");
if (!k) { anota("sin k"); } else { let z = 4; anota(z); }
console.log(salida.join("\n"));
