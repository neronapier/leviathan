function d(a, b = 2, c = a + b) { return a + b + c; } print(d(1), d(1, 5), d(1, undefined, 0), d.length);
function r(a, ...x) { return x.length + ":" + x.join() + ":" + a; } print(r(1), r(1, 2, 3)); function e({ a, b: { c = 5 } = {} }, [p, , q = 7] = [1, 2]) { return [a, c, p, q].join(); } print(e({ a: 1 }), e({ a: 1, b: { c: 2 } }, [3, 4, 5]));
function sp(...v) { return Math.max(...v, 3) + [...v, ...v].length; } print(sp(1, 9), sp()); print([..."héy"].join("-"), [...new Set([1, 1, 2])].length, String(...[5]));
function un(a, a2) { a = a || "x"; if (a2 === undefined) a2 = a + "2"; return a + a2; } print(un(), un("y", "z"));
const o = { m(a = 1, { z } = { z: 9 }) { return a + z; } }; print(o.m(), o.m(5, { z: 1 }));
