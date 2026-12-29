const f = (a) => a * 2, g = () => ({ k: 1 }), h = (a, b) => { const c = a + b; return c * c; }; print(f(4), g().k, h(1, 2), f.name, h.length);
function T() { this.v = 3; this.m = () => this.v; this.n = () => [1].map(() => this.v + arguments.length)[0]; } const t = new T(1, 2); const { m, n } = t; print(m(), n());
print([3, 1, 2].sort((a, b) => a - b).map((x) => x + 1).join()); try { new f(1); } catch (e) { print(e.name); }
const comp = (...fs) => (x) => fs.reduce((v, f) => f(v), x); print(comp((x) => x + 1, (x) => x * 10)(4));
