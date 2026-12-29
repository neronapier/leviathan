// Miembros privados, estáticos y claves calculadas.
(function () {
class P { get #g() { return 1; } set #g(v) { print(v); } t(o) { this.#g = this.#g + 5; return #g in o; } }
print(new P().t(new P()));
})();
(function () {
class P { static #sm() { return 4; } static { this.z = 7; print(P.#sm()); } }
print(P.z);
})();
(function () {
class P { [Symbol.iterator]() {} ['k' + 1] = 2; static [print('a')] = 3; }
print(new P().k1);
})();
