// Saltos y retornos que atraviesan uno o varios `finally`; lo que va detrás se calcula después de ellos.
(function () {
function a(x) { for (let i = 0; i < 3; i++) { try { if (x > i) continue; if (x == 7) break; print(i); } finally { print("f" + i); } } return x; }
print(a(1), a(7));
})();
(function () {
function a(x) { try { print(x); if (x > 2) return 5; } finally { if (x == 4) return 9; print("f"); } return 1; }
print(a(1), a(3), a(4));
})();
(function () {
function a(x) { w: while (x-- > 0) { try { try { if (x == 2) continue w; if (x == 1) break w; } finally { print("i", x); } } finally { print("e", x); } } return x; }
print(a(1), a(3), a(4));
})();
(function () {
function a(x) { try { throw x; } catch (e) { print("c", e); if (e > 2) return "r"; } finally { print("f"); } return "z"; }
print(a(1), a(3));
})();
(function () {
function a(x) { switch (x) { case 1: try { print("t"); break; } finally { print("f"); } case 2: print("dos"); } do { try { x++; } finally { print(x); if (x > 5) break; } } while (x < 9); return x; }
print(a(1), a(2), a(5));
})();
(function () {
function a(x) { try { return x; } finally { try { print("g"); } finally { print("h"); } } }
function b(x) { for (const y of x) { try { if (y > 2) return y; } finally { print("q" + y); } } }
function c(x) { try { for (const y of x) { if (y == 2) return "c" + y; print(y); } } catch (e) { print(e); } finally { print("fc"); } }
print(a(1), b([1, 2, 3]), c([1, 2]), c([4]));
})();
(function () {
function c(x) { try { for (const y of x) { if (y == 2) return "c" + y; print(y); } } catch (e) { print(e); } }
print(c([1, 2]), c([4]));
})();
(function () {
function c(x) { try { for (const y of x) { if (y == 2) return "c" + y; print(y); } } catch (e) { print(e); } finally { print("fc"); } }
print(c([1, 2]), c([4]));
})();
(function () {
function a(x) { w: while (x > 0) { try { try { if (x == 1) break w; x--; } finally { print("i", x); } } finally { x += 10; if (x > 30) x = -5; } } return x; }
function b(x) { do { try { if (x == 1) break; } finally { x += 10; } } while (x < 5); return x; }
function c(x) { try { if (x == 1) return x; } finally { x += 10; } return x; }
print(a(1), a(3), a(4), b(1), b(2), c(1), c(2));
})();
