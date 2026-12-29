// Arranque de una aplicación con bytenode: el programa va compilado en `cuentas.jsc`, junto a este archivo.
const v8 = require("v8"), vm = require("vm"), fs = require("fs"), path = require("path");
v8.setFlagsFromString("--no-lazy");
v8.setFlagsFromString("--no-flush-bytecode");
const b = fs.readFileSync(path.join(__dirname, "cuentas.jsc"));
// V8 solo acepta la caché si la longitud (o el resumen) del fuente es la suya: aquí basta el fuente original, si se da.
const s = new vm.Script(fs.readFileSync(process.env.FUENTE || process.argv[2], "utf8"), { cachedData: b, filename: "programa.js" });
if (s.cachedDataRejected) throw new Error("caché rechazada");
const m = { exports: {} };
s.runInThisContext()(m.exports, require, m, __filename, __dirname);
const { Cuenta, resumen, ruta, total } = m.exports;
const a = new Cuenta("Pérez Juan", 5).ingresa(3.5), c = new Cuenta("Gonzales Alberto");
try { a.ingresa(0); } catch (e) { console.log(e.name, e.message); }
resumen([a, c]).then((t) => console.log(t, ruta("x"), total(), Cuenta.length));
