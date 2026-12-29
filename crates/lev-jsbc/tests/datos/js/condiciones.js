function f(a, b, c) { if (a && b || c) return 1; if (!a && (b || !c)) return 2; return a ? b ? 3 : 4 : 5; } for (var i = 0; i < 8; i++) print(f(i & 1, i & 2, i & 4));
function g(a, b) { return a && b; } function h(a, b) { return a || b; } print(g(0, 1), g(1, 2), h(0, "x"), h(3, 1), g("", 1) === "");
function k(a) { var x = a || { d: 1 }; var y = a && a.b && a.b.c; var z = a ? "s" : "n"; return [x.d, y, z].join(); } print(k(), k({ d: 2 }), k({ d: 3, b: { c: 4 } }));
function n(a) { return !!a; } function m(a) { if (!a) { return "no"; } else if (a === 1) { return "uno"; } else if (a > 10) { print("alto"); } else { print("bajo"); } return "fin"; } print(n(0), n("a"), m(0), m(1), m(5), m(50));
function cad(a, b, c, d) { return a > b ? a > c ? "a" : "c" : b > d ? "b" : (c || d) && "e"; } print(cad(3, 2, 1, 0), cad(3, 2, 5, 0), cad(1, 2, 0, 1), cad(1, 2, 0, 3), cad(1, 2, 0, 0) , cad(1, 1, 0, 2));
function ef(x) { print("ef" + x); return x; } if (ef(0) || ef(1) && ef(2)) print("si"); if (ef(1) && !ef(0)) print("si2"); print(ef(0) ? ef(1) : ef(2));
function nan(a, b) { if (a < b) return "<"; if (!(a >= b)) return "nan"; return ">="; } print(nan(1, 2), nan(NaN, 1), nan(3, 1), nan(undefined, 1));
function vac(a) { if (a) {} else { print("vacio"); } if (a) { print("lleno"); } else {} } vac(0); vac(1);
