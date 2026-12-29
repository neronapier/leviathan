function f(a, b) { return [a + b, a - b, a * b, a / b, a % b, a ** b, a & b, a | b, a ^ b, a << b, a >> b, a >>> b, -a, +a, ~a, !a]; }
print(f(7, 3).join()); print(f(-7, 3).join()); print(f(2.5, -1).join()); print(f("5", "2").join()); print(f(null, undefined).join());
print(0.1 + 0.2, 1e21, 1e-7, 123456789012, -0, 1 / -0, NaN, Infinity, -Infinity, 0xffffffff | 0, 5e-324, 1.7976931348623157e308);
var x = 5; x += 3; x *= 2; x -= 1; x /= 3; x %= 4; x <<= 2; x |= 1; x ^= 7; x &= 12; print(x);
print(typeof 1, typeof "a", typeof undefined, typeof null, typeof f, typeof {}, typeof noExiste, void 0);
function g(n) { var a = n++; var b = ++n; var c = n--; var d = --n; return [a, b, c, d, n].join(); } print(g(5), g("5"));
print((1, 2, 3), "a" + 1 + 2, 1 + 2 + "a", "3" * "4", [] + {}, [1] == 1, null == undefined, null === undefined, NaN != NaN);
print(-(2 ** 2), (-2) ** 2, 2 ** 3 ** 2, (2 ** 3) ** 2, 10 - (5 - 2), 10 - 5 - 2, 100 / (10 / 2), - -5, 7 - -3);
