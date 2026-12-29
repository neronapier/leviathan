// Lo que hace Hermes cuando compila `let` y `const` como `var`.
function f(k) { try { if (k) { x; } var x = 5; return x; } catch (e) { return e.name; } } print(f(0), f(1)); function g() { var r = () => y; try { r(); } catch (e) { print(e.name); } var y = 3; return r(); } print(g());
