// Un real que pasa por varias funciones, con un entero en el otro registro, y campos que son puntero o real.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define F __attribute__((noinline, noclone))
F double bits(uint64_t v) { union { uint64_t a; double b; } u; u.a = v; return u.b; }
F uint64_t de(double v) { union { uint64_t a; double b; } u; u.b = v; return u.a; }
F double valor(uint64_t v) { return bits(v); }
F double ranura(uint64_t *p, int i) { return valor(p[i]); }
F void siembra(uint64_t *p) { srand((unsigned)(long)ranura(p, 1)); }
F int cabe(uint64_t v) { return (int)valor(v); }
struct nodo { union { double n; struct nodo *p; long i; } v; int clase; };
F int iguales(const struct nodo *a, const struct nodo *b) {
    if (a->clase != b->clase) return 0;
    switch (a->clase) { case 0: return a->v.i == b->v.i; case 1: return a->v.n == b->v.n; case 2: return a->v.p == b->v.p || iguales(a->v.p, b->v.p); default: return 1; }
}
int main(int n, char **a) {
    uint64_t p[3] = { 5, 0x4059000000000000, 0 };
    siembra(p); p[2] = de(n * 2.5);
    printf("%d %d %g %d\n", cabe(p[1]), cabe(p[2]), ranura(p, 2), rand() % 1000);
    struct nodo x[] = { { { .n = 1.5 }, 1 }, { { .n = 1.5 }, 1 }, { { .n = -0.0 }, 1 }, { { .n = 0.0 }, 1 }, { { .n = 0.0 / (n - 1) }, 1 }, { { .i = 7 }, 0 }, { { .i = 7 }, 0 }, { { .n = 0 }, 3 } }, y[] = { { { .p = x }, 2 }, { { .p = x + 1 }, 2 }, { { .p = x + 5 }, 2 } };
    for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) putchar('0' + iguales(x + i, x + j));
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) putchar('0' + iguales(y + i, y + j));
    putchar('\n');
    return 0;
}
