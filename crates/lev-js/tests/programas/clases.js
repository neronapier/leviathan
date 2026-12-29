// Clases, generadores, asincronía, desestructuración y cierres.
class Punto {
  #oculto = 1; static total = 0;
  constructor(ejeX, ejeY, _nota) { this.ejeX = ejeX; this.ejeY = ejeY; this._nota = _nota; Punto.total++; }
  get suma() { return this.ejeX + this.ejeY + this.#oculto; }
  static desde({ ejeX: a, ejeY: b = 7, ...resto }) { return new Punto(a, b, JSON.stringify(resto)); }
  *[Symbol.iterator]() { yield this.ejeX; yield* [this.ejeY, this.suma]; }
}
class Punto3 extends Punto { constructor(a, b, c) { super(a, b, "3d"); this.c = c; } toString() { return `(${[...this].join(", ")}; ${this.c})`; } }
function Cuenta(titular, saldo) { this.titular = titular; this.saldo = saldo; }
Cuenta.prototype.mueve = function (cantidad) { return this.saldo += cantidad, this; };
const { titular: quien, saldo: cuanto, falta: nada = "ninguno" } = new Cuenta("Gonzales Alberto", 100).mueve(-30).mueve(5);
console.log(quien, cuanto, nada);
console.log(String(new Punto3(1, 2, 3)), Punto.desde({ ejeX: 1, otro: [1] })._nota, Punto.total);
const espera = (ms, valor) => new Promise((bien) => setTimeout(() => bien(valor), ms));
async function* cuenta(n) { for (let i = 0; i < n; i++) { if (i === 2) continue; yield await espera(1, i * i); } }
const fs = [];
for (let i = 0; i < 3; i++) fs.push(() => i);
for (var j = 0; j < 3; j++) fs.push(() => j);
console.log(fs.map((f) => f()).join());
(async () => {
  let total = 0;
  for await (const x of cuenta(5)) total += x;
  const [r1, , r3 = 9, ...cola] = await Promise.all([espera(2, "a"), 1, undefined, 4, 5]);
  console.log(total, r1, r3, cola);
  try { await Promise.reject(new Error("rechazo")); } catch ({ message: m }) { console.log(m); }
  const o = { a: { b: null } };
  console.log(o?.a?.b?.c, o.x?.(), o.a.b ?? "defecto", 2 ** 10, 10n ** 20n);
  console.log([3, 1, 2].sort((x, y) => x < y ? 1 : x > y ? -1 : 0), /a(?<n>\d)/u.exec("a5").groups.n);
  const etiqueta = (t, ...v) => t.raw.join("_") + v.join("");
  console.log(etiqueta`x${1}\n${2}`, [..."ñ😀"].length, "\u2028".length);
  let cadena = ""; for (const c in { uno: 1, dos: 2 }) if (c !== "uno") cadena += c; console.log(cadena);
  const mapa = new Map([["k", 1]]); for (const [clave, valor] of mapa) console.log(clave, valor);
})();
