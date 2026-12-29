const fs = require('fs');
const { cobrar, Caja: Registro } = require('./caja');
let total = 0;
const IVA = 4;

class Articulo {
  #oculto = 1;
  constructor(base) { this.base = base; }
  valor() { return this.base * IVA + this.#oculto; }
  ver() { return 'articulo ' + this.valor(); }
}
class Libro extends Articulo {
  constructor(base) { super(base); this.leido = false; }
  valor() { return this.base * 2; }
  ver() { return super.ver() + '!'; }
}
function Pan(base) { this.base = base; }
Pan.prototype.valor = function () { return redondear(this.base); };

const redondear = (n) => Math.floor(n);
function sumar(ps) {
  for (const p of ps) total += p.valor();
  return total;
}
function recursiva(n) { return n < 2 ? n : recursiva(n - 1) + recursiva(n - 2); }
const utiles = {
  doble(n) { return this.vuelta(n) * 2; },
  vuelta: (n) => redondear(n),
};
function tapada() {
  const redondear = (x) => x;
  return redondear(3);
}
function principal() {
  const l = new Libro(3), p = new Pan(2);
  const r = new Registro();
  console.log(l.ver(), p.valor(), utiles.doble(2), tapada(), r);
  [1, 2].forEach((x) => recursiva(x));
  fs.readFileSync('nada.txt');
  return cobrar(sumar([l, p]));
}
exports.principal = principal;
exports.sumar = sumar;
if (require.main === module) principal();
