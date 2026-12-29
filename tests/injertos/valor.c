// Estructuras por valor en la pila, con registros libres, y reales que llegan en la pila.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define F __attribute__((noinline, noclone))
struct tabla { unsigned usa, log, cubo, minimo, ritmo; };
struct trozo { char *datos; size_t tam, total; };
F size_t tam_tabla(struct tabla t) { size_t h = (size_t)1 << t.log, c = t.log < t.cubo ? t.log : t.cubo; return t.usa == 1 ? ((size_t)1 << (t.log - c)) + h * 8 : 0; }
F void suelta(struct trozo t) { free(t.datos); }
F int guarda(long *n, struct trozo t, int k) { *n += t.tam * k + t.total; return t.datos[k]; }
F struct trozo nuevo(int k) { struct trozo t = { malloc(k + 1), k, k * 3 }; memset(t.datos, 'a' + k, k); t.datos[k] = 0; return t; }
F double nueve(double a, double b, double c, double d, double e, double f, double g, double h, double i, double j) { return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i - j; }
int main(void) {
    long n = 0;
    for (unsigned k = 1; k < 9; k++) {
        struct tabla t = { k & 1, k + 4, 3 + k / 2, 1, 2 };
        struct trozo x = nuevo(k);
        int c = guarda(&n, x, k / 2);
        printf("%zu %d %s %ld %.2f\n", tam_tabla(t), c, x.datos, n, nueve(k, 1, 2, 3, 4, 5, 6, 7, k * .5, 9));
        suelta(x);
    }
    return 0;
}
