function f(l) { const r = []; for (const x of l) { if (x === 2) continue; if (x === 5) break; r.push(x); } return r.join(); } print(f([1, 2, 3, 5, 6]), f("abc"), f(new Set([9, 9, 8])));
const it = { [Symbol.iterator]() { let i = 0; return { next() { return { value: i, done: i++ > 3 }; }, return() { print("cierra"); return {}; } }; } };
for (const x of it) { print(x); if (x === 1) break; } function g() { for (const x of it) { if (x === 2) return "r" + x; } } print(g()); try { for (const x of it) { throw "e" + x; } } catch (e) { print(e); } for (const x of it) print(x);
function dos(m) { let s = 0; sal: for (const f of m) { for (const c of f) { if (c < 0) continue sal; if (c > 100) break sal; s += c; } s += 1000; } return s; } print(dos([[1, 2], [3, -1, 50], [4], [200, 1], [7]]));
const mp = new Map([["a", 1], ["b", 2]]); let t = ""; for (const [k, v] of mp) t += k + v; print(t); try { for (const x of 5) print(x); } catch (e) { print(e.name); }
