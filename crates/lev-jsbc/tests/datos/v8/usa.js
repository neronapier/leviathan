// node usa.js modulo.js : carga lo que entrega un guion de bytenode, como hace él.
const vm = require("vm"), fs = require("fs");
const m = { exports: {} };
vm.runInThisContext(fs.readFileSync(process.argv[2], "utf8"))(m.exports, require, m, "", "");
const { Cuenta, resumen, ruta, total } = m.exports;
const a = new Cuenta("Pérez Juan", 5).ingresa(3.5), b = new Cuenta("Gonzales Alberto");
try { a.ingresa(0); } catch (e) { console.log(e.name, e.message); }
resumen([a, b]).then((t) => console.log(t, ruta("x"), total(), Cuenta.length));
