// Estructuras por valor de las que se toma la dirección, a través de varias llamadas, y una grande copiada de golpe.
#include <stdio.h>
#include <stdlib.h>
#define F __attribute__((noinline, noclone))
struct memoria { void *(*pide)(void *, size_t); void (*suelta)(void *, void *); void *dato; };
struct opciones { long v[27]; };
struct cosa { int n; struct memoria m; char *t; };
F void *pide(void *d, size_t n) { ++*(int *)d; return malloc(n); }
F void suelta(void *d, void *p) { --*(int *)d; free(p); }
F void *toma(size_t n, struct memoria m) { return m.pide ? m.pide(m.dato, n) : malloc(n); }
F void deja(void *p, struct memoria m) { if (!p) return; if (m.suelta) m.suelta(m.dato, p); else free(p); }
F void vacia(struct cosa *c, struct memoria m) { char *t = c->t; c->t = 0; c->n = 0; deja(t, m); }
F void cierra(struct cosa *c) { struct memoria m = c->m; vacia(c, m); deja(c, m); }
F struct cosa *abre(int n, struct memoria m) { struct cosa *c = toma(sizeof *c, m); c->n = n; c->m = m; c->t = toma(n + 1, m); return c; }
F void dobla(struct opciones *o) { for (int k = 0; k < 27; k++) o->v[k] *= 2; }
F long suma(int a, struct opciones o) { long s = a; dobla(&o); for (int k = 0; k < 27; k++) s += o.v[k] * k; return s; }
F long pasa(int a, struct opciones *o) { return a > 2 ? suma(a, *o) : suma(-a, *o) + 1; }
int main(void) {
    int vivos = 0;
    struct memoria m = { pide, suelta, &vivos }, z = { 0 };
    struct opciones o;
    for (int k = 0; k < 27; k++) o.v[k] = k * k - 5;
    for (int k = 0; k < 5; k++) {
        struct cosa *c = abre(k * 3, k & 1 ? m : z);
        printf("%d %d ", c->n, vivos); cierra(c); printf("%d %ld\n", vivos, pasa(k, &o));
    }
    return 0;
}
