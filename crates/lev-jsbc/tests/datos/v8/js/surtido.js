function __marca() {}
async function* ag(x) { const r = yield x; yield* r; await r; return 5; }
function sp(f, a, b) { f(...a, 1); f.g(1, ...b); new f(...a); return [1, ...a, 2, ...b]; }
function de([a, , b = 3, ...c], { d, e: { f }, ...g }) { [a.x, b] = [b, a]; return `x${a}y${d}`; }
function sw(x) { switch (x) { case 1: return 1; case 2: return 3; case 3: case 4: return 8; case 5: return 4; case 6: return 5; case 7: return 6; default: return 9; } }
class P { #a = 1; static #b = 2; #m() { return this.#a; } get #g() { return 1; } set #g(v) {} static #sm() {} t(o) { this.#g = this.#m() + this.#g; return #a in o; } static { this.z = P.#b; P.#sm(); } [Symbol.iterator]() {} ['k' + 1] = 2; }
class Q extends P { constructor(a) { const f = () => super(a); f(); } m() { return super.t(1) + super.z; } set v(x) { super.v = x; } }
function opt(a) { return a?.b?.(1) ?? (a ||= 3); }
function lets() { const r = []; for (let i = 0; i < 3; i++) r.push(() => i); { let z = 1; r.push(() => z++); } return r; }
var o = { a: 1, f() { return super.x; }, get b() { return 1; }, ['c']: 2, ...{ q: 1 }, __proto__: null };
function args(a) { arguments[0] = 2; return a + arguments.length; }
const arr = (...r) => { r[0] += 1; delete r.x; return typeof r === 'object' && void 0; };
(function yo(n) { return n ? yo(n - 1) : /a+/gi; })(3);
label: for (;;) { try { break label; } finally { print(1); } }
P.prototype.a = 1; P.prototype.b = 2;
const fn = function (...a) { fn.n = (fn.n || 0) + a.length; }; fn.g = (...a) => print("g", a.join());
print(sp(fn, [1, 2], [3]).join(), fn.n);
print(de([{ y: 1 }, 2, undefined, 4, 5], { d: 6, e: { f: 7 }, h: 8 }));
print([1, 2, 3, 4, 5, 6, 7, 8].map(sw).join(), args(5, 6), opt(null), opt({ b: (x) => x + 1 }), arr(1));
print(lets().map((f) => f()).join(), P.z, new P().k1, new Q().k1, Object.keys(o).join(), Object.getPrototypeOf(o) === null);
try { new Q().m(); } catch (e) { print(e.name); }
const qv = new Q(); qv.v = 4; print(qv.v, new P().t(qv), new P().t({}));
(async () => { const g = ag(1); print(JSON.stringify([await g.next(), await g.next([2, 3]), await g.next(), await g.next(), await g.next()])); })();
