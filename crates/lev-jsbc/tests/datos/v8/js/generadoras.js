function fo(xs) { for (const x of xs) { if (x > 3) break; if (x < 0) return x; print(x); } }
async function fa(xs) { for await (const x of xs) print(x); }
function* sg(a) { try { const q = yield a; yield* a; } finally { print(1); } return 2; }
function fi(o) { for (const k in o) { if (k === 'z') continue; print(k); } }
class A { constructor(x) { this.x = x; } } class B extends A { constructor(x, ...r) { super(x, ...r); this.y = 1; } } class C extends A { z = 1; constructor() { super(1); return this; } }
print(fo([1, 2, 5, 3]), fo([1, -2]));
const s1 = sg([7, 8]); print(JSON.stringify([s1.next(), s1.next(3), s1.next(), s1.next(), s1.next()]));
fi({ a: 1, z: 2, b: 3 });
print(JSON.stringify([new B(4, 5), new C()]));
fa([3, Promise.resolve(4)]);
