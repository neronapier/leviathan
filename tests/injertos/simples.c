// `float` que se devuelven con restos del `double` en la mitad alta, y enteros calculados comparando reales.
#include <stdio.h>
#define F __attribute__((noinline, noclone))
struct lector { const unsigned char *b; int n, k; };
F float parte(struct lector *l) {
    if (l->k >= l->n) { l->k = l->n; return 0.0; }
    int v = l->b[l->k++];
    float f = (float)((v & 127) * (1.0 / 127.0));
    return v & 128 ? -f : f;
}
F void vector(struct lector *l, float *v) { v[0] = parte(l); v[1] = parte(l); v[2] = parte(l); v[1] += v[0] * v[2]; }
F float limita(struct lector *l, float a, float b) { float x = parte(l); return x < a ? a : x > b ? b : x; }
F int lado(const float *a, const float *b, const float *p) {
    float x = a[0] * p[0] + a[1] * p[1] + a[2] * p[2], y = b[0] * p[0] + b[1] * p[1] + b[2] * p[2];
    int r = x >= p[3];
    return y < p[3] ? r | 2 : r;
}
F int fuera(const float *a, const float *b, const float (*p)[4]) { return lado(a, b, p[0]) == 2 || lado(a, b, p[1]) == 2 || lado(a, b, p[2]) == 2; }
// Llamadas por tabla: nadie dice si devuelven un `float` ni cuántos reales reciben.
struct objeto { const struct tabla *t; float valor, minimo; int fijo; };
struct tabla { float (*mide)(struct objeto *, float); int (*vale)(struct objeto *, float); void (*ajusta)(struct objeto *, float *); void (*guarda)(struct objeto *, const float *, int); };
F float mide(struct objeto *o, float x) { return o->valor * .5f + x; }
F int vale(struct objeto *o, float x) { return x > o->minimo && !o->fijo; }
F void ajusta(struct objeto *o, float *x) { if (*x < o->minimo) *x = o->minimo; }
F void guarda(struct objeto *o, const float *x, int n) { for (int k = 0; k < n; k++) o->valor += x[k]; }
F void pon(struct objeto *o, float x) {
    float y = x;
    if (o->t->vale(o, x) && o->t->vale(o, x + 1)) { o->valor = y; return; }
    o->t->ajusta(o, &y);
    o->valor = y;
}
F void suma(struct objeto *o) { float v[3]; v[0] = o->t->mide(o, 2.5f); v[1] = o->valor; v[2] = o->minimo; o->t->guarda(o, v, 3); }
int main(void) {
    unsigned char b[40]; for (int k = 0; k < 40; k++) b[k] = k * 53 + 7;
    struct lector l = { b, 38, 0 };
    float v[4][3], p[3][4] = { { 1, 0, .5f, .25f }, { -1, 1, 0, -.5f }, { 0, -2, 1, 1 } };
    for (int r = 0; r < 4; r++) {
        for (int k = 0; k < 3; k++) { vector(&l, v[k]); printf("%.6f %.6f %.6f\n", v[k][0], v[k][1], v[k][2]); }
        printf("%d %d %.6f\n", lado(v[0], v[1], p[r % 3]), fuera(v[1], v[2], p), limita(&l, -.5f, .5f));
    }
    static const struct tabla t = { mide, vale, ajusta, guarda };
    struct objeto o = { &t, 1.25f, -.75f, 0 };
    for (int k = -3; k < 4; k++) { o.fijo = k == 2; pon(&o, k * .5f); printf("%.6f", o.valor); suma(&o); printf(" %.6f\n", o.valor); }
    return 0;
}
