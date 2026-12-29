// electron hacer_asar.js salida.asar nombre=archivo… : paquete de Electron con esos archivos en su raíz (con ELECTRON_RUN_AS_NODE=1).
process.noAsar = true;
const fs = require('fs');
const [, , sal, ...v] = process.argv;
const files = {}, datos = [];
let offset = 0;
for (const x of v) {
  const [n, f] = x.split('=');
  const b = fs.readFileSync(f);
  files[n] = { size: b.length, offset: String(offset) };
  offset += b.length;
  datos.push(b);
}
const j = Buffer.from(JSON.stringify({ files })), r = (j.length + 3) & ~3;
const c = Buffer.alloc(16 + r);
[4, r + 8, r + 4, j.length].forEach((x, i) => c.writeUInt32LE(x, i * 4));
j.copy(c, 16);
fs.writeFileSync(sal, Buffer.concat([c, ...datos]));
