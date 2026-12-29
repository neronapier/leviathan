(function (exports, require, module, __filename, __dirname) { "use strict";
const { join } = require("path");
let abiertos = 0;
class Cuenta {
  #saldo;
  constructor(titular, saldo = 0) { this.titular = titular; this.#saldo = saldo; abiertos++; }
  ingresa(n) { if (n <= 0) throw new RangeError("importe " + n); this.#saldo += n; return this; }
  get saldo() { return this.#saldo; }
}
async function resumen(cuentas) {
  const lineas = [];
  for (const { titular, saldo } of cuentas) lineas.push(`${titular}: ${saldo.toFixed(2)}`);
  await null;
  return lineas.join("\n");
}
module.exports = { Cuenta, resumen, ruta: (n) => join("datos", n), total: () => abiertos };
});
