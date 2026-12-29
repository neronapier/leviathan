// Lo que hace Hermes cuando compila `let` y `const` como `var`.
var fs = []; for (var i = 0; i < 3; i++) { var j = i * 2; fs.push(() => i + j); } print(fs.map((f) => f()).join()); var gs = []; for (var x of [1, 2, 3]) gs.push(() => x); print(gs.map((f) => f()).join()); var hs = {}; for (var k in { a: 1, b: 2 }) hs[k] = () => k; print(hs.a(), hs.b());
var n = 0; var ws = []; while (n < 3) { var c = n; ws.push(() => c++); n++; } print(ws[0](), ws[0](), ws[1](), ws[2]());
