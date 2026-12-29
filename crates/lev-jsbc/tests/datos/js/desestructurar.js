const [a, , b = 3, ...c] = [1, 2, undefined, 4, 5]; print(a, b, c.join()); const { x, y: { z = 8 } = {}, ...resto } = { x: 1, y: { z: 2 }, p: 3, q: 4 }; print(x, z, JSON.stringify(resto));
let p = 1, q = 2; [p, q] = [q, p]; print(p, q); const ob = {}; ({ a: ob.k, b: ob["j"] = 5 } = { a: 7 }); print(ob.k, ob.j);
for (const [k, v] of Object.entries({ a: 1, b: 2 })) print(k + v); function f({ length }) { return length; } print(f("cinco"));
try { const { w } = null; } catch (e) { print(e.name); } try { const [w] = {}; } catch (e) { print(e.name); } const k = "din"; const { [k]: din = "no" } = { din: "si" }; print(din);
const it = { [Symbol.iterator]() { let i = 0; return { next() { return { value: i++, done: false }; }, return() { print("cerrado"); return {}; } }; } }; const [i1, i2] = it; print(i1, i2);
