// Recorridos y desestructuración con salidas de todas clases.
(function () {
function dos(l) { for (const x of l) { for (const y of x) { if (y > 3) return y; if (y == 2) continue; print(y); } } }
print(dos([[1, 2], [3, 4], [5]]));
})();
(function () {
function* g(l) { for (const y of l) { yield y; } }
print([...g([1,2])].join());
})();
(function () {
async function g(l) { let s = 0; for await (const y of l) { s += y; } print(s); }
g([1, 2]);
})();
(function () {
function de([a, , b = 3, ...c]) { return a + b + c.length; }
print(de([1, 2, undefined, 4, 5]));
})();
(function () {
const l=[]; for (const x of [1, 2, 3]) { if (x == 2) continue; if (x > 2) break; l.push(x); } print(l.join());
})();
