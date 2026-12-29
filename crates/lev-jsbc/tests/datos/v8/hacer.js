// node hacer.js entrada.js salida.jsc : caché de código tras compilarlo todo, como bytenode.
const v8 = require('v8'), vm = require('vm'), fs = require('fs');
const [, , ent, sal, modo] = process.argv;
if (modo !== 'perezoso') { v8.setFlagsFromString('--no-lazy'); if (+process.versions.v8.split('.')[0] >= 9) v8.setFlagsFromString('--no-flush-bytecode'); }
const s = new vm.Script(fs.readFileSync(ent, 'utf8'), { filename: 'programa.js' });
fs.writeFileSync(sal, s.createCachedData());
