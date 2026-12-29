// Formas que solo conserva el bytecode de V8: nombres, flechas, clases y literales.
"use strict";
class Punto { static #n = 0; static total() { return Punto.#n; } x = 1; #y; constructor(y = 2) { this.#y = y; Punto.#n++; } get y() { return this.#y; } set y(v) { this.#y = v * 2; } suma({ x, y } = this) { return x + y; } static { this.origen = new Punto(0); } async espera() { return await this.#y; } *[Symbol.iterator]() { yield this.x; yield this.#y; } }
class Punto3 extends Punto { z = this.x + 5; constructor(...a) { super(...a); this.w = () => super.suma() + this.z; } suma() { return super.suma() * 10; } get [`k${1 + 1}`]() { return "k"; } static total() { return "T" + super.total(); } }
const a = new Punto(), b = new Punto3(7);
a.y = 4;
print(a.y, a.suma(), b.suma(), b.w(), b.k2, [...b].join(), Punto.total(), Punto3.total(), Punto.origen.y, Punto3.name, a.suma.name);
const o = { __proto__: { h() { return "h"; } }, h() { return super.h() + "o"; }, async *ag() { yield 1; }, "con guion": 1, ["c" + 1]: 2, 5: 3, get v() { return 1; }, set v(x) { print("set", x); } };
o.v = 3;
print(o.h(), Object.keys(o).join(), o.v, o.ag.name);
const suma = (x, y = x) => x + y, id = x => x, par = (x) => ({ x });
print(suma(2), id.name, JSON.stringify(par(3)), suma.length, (function yo(n) { return n ? n * yo(n - 1) : 1; })(5));
const n = 12345678901234567890123n, neg = -5n;
print(String(n * 2n + neg), typeof n, 2n ** 70n === 1180591620717411303424n);
let s = 0;
for (const { a: q, ...r } of [{ a: 1, b: 2 }, { a: 3, c: 4 }]) { s += q; print(JSON.stringify(r)); }
s ??= 9; s ||= 8; s &&= s + 1;
print(s, o?.nada?.x, o.nada?.(), delete o.c1, "c1" in o, void 0);
const fs = []; for (let i = 0; i < 3; i++) fs.push(() => i++); print(fs.map((f) => f() + f()).join());
try { tarde; let tarde = 1; } catch (e) { print(e.name, e.message); }
try { const c = 1; c = 2; } catch (e) { print(e.name, e.message); }
try { new (class extends Punto { constructor() { } })(); } catch (e) { print(e.name); }
try { Punto.prototype.suma.call({}, null); } catch (e) { print(e.name); }
switch (s) { case 0: case 1: print("uno"); break; case 5: print("cinco"); case 6: print("seis"); break; default: print("otro"); }
print(/a(?<n>b+)/giu.exec("xABB").groups.n, `a${s}b${"c"}`, String.raw`\n${1}`, [1, , 3].length, [..."ab", ...[1]].join());
label: { if (s) break label; print("no"); }
print(typeof noexiste, (function () { return new.target === undefined; })());
import("node:path").then((m) => print(typeof m.join, m.join("a", "b")), (e) => print(e.name));
