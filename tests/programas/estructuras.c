#include <stdio.h>
typedef struct { double x, y; } Punto;
typedef struct { long a, b, c; } Terna;
typedef struct { int n; char e; } Corta;
__attribute__((noinline)) static Punto girar(Punto p) { return (Punto){-p.y, p.x}; }
__attribute__((noinline)) static Terna terna(long n) { return (Terna){n, n * n, n * n * n}; }
__attribute__((noinline)) static Corta corta(int n) { return (Corta){n * 2, (char)('a' + n)}; }
__attribute__((noinline)) static long total(Terna t) { return t.a + t.b - t.c; }
int main(void) {
    Punto p = {1.5, -2};
    for (int i = 0; i < 3; i++) { p = girar(p); printf("(%.1f, %.1f) ", p.x, p.y); }
    Terna t = terna(7);
    Corta c = corta(4);
    printf("\n%ld %ld %ld %ld\n%d %c\n", t.a, t.b, t.c, total(t), c.n, c.e);
    return 0;
}
