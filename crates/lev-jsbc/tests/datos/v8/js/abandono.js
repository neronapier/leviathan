// Abandonar un recorrido o una generadora cierra lo que tenía abierto, y en qué orden.
const it = (n) => { let i = 0; return { [Symbol.iterator]() { return this; }, next() { print("sig", n); return { value: i++, done: i > 4 }; }, return(v) { print("cierra", n); return { value: v, done: true }; } }; };
function primero(x) { for (const y of x) return y; }
function pares(x) { const r = []; for (const y of x) { if (y % 2) continue; r.push(y); if (r.length > 1) break; } return r.join(); }
function rotulo(x) { fuera: for (const a of x) { for (const b of it("dentro")) { if (b > a) continue fuera; if (a > 1) break fuera; print(a, b); } } return "fin"; }
function falla(x) { try { for (const y of x) { if (y) throw "e" + y; } } catch (e) { return e; } }
function* genera(x) { try { const [a, b = yield "falta"] = x; yield a + b; } finally { print("limpia"); } }
function* anida() { try { yield* genera(it("g")); yield 1; } finally { yield "tras"; print("ultimo"); } }
print(primero(it("a")));
print(pares(it("b")));
print(rotulo(it("c")));
print(falla(it("d")));
const [p, , ...q] = it("e");
print(p, q.join());
const [z] = it("f");
print(z);
const g = genera([1]);
print(JSON.stringify(g.next()), JSON.stringify(g.return(7)), JSON.stringify(g.next()));
const h = genera([1]);
h.next();
print(JSON.stringify(h.next(5)), JSON.stringify(h.next()));
const k = anida();
k.next();
print(JSON.stringify(k.return(9)), JSON.stringify(k.next()), JSON.stringify(k.next()));
(async () => {
  async function* fuente() { try { yield 1; yield 2; yield 3; } finally { print("fuente cerrada"); } }
  for await (const v of fuente()) { if (v > 1) break; print(v); }
  async function* pasa() { const r = yield* fuente(); return r; }
  const w = pasa();
  print(JSON.stringify(await w.next()), JSON.stringify(await w.return(4)));
  try { for await (const v of [Promise.reject("no")]) print(v); } catch (e) { print(e); }
})();
