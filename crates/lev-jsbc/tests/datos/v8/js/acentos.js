// Nombres con letras de fuera de ASCII.
var año = 1; let señal = 2; const π = 3; function añade(número) { return número + año; }
class Niño { #edad = 5; get años() { return this.#edad; } }
print(añade(señal), π, new Niño().años, Niño.name, añade.name, typeof señal, typeof nohay_ñ);
señal++; print(señal); { let ü = [1]; print((() => ü.length)()); }
