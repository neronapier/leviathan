// Funciones a las que solo se llega por un puntero: nadie más dice que devuelven algo.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define F __attribute__((noinline, noclone))
struct hoja { void *dato; struct hoja *sig, *mas; unsigned k; struct cache *de; struct hoja *antes, *despues; };
struct cache { struct hoja *libres, **cubos; void *bloque; int tam, n, por; unsigned hojas, reciclables; };
struct metodos { void *(*pide)(struct cache *, unsigned, int); double (*media)(const double *, int); int (*suelta)(struct cache *, void *); float (*mitad)(float); };
void *(*volatile reserva)(size_t) = malloc;
static int inicia(struct cache *c) {
    if (c->n == 0 || c->hojas) return 0;
    char *b = c->bloque = reserva((size_t)c->por * (c->n < 0 ? -c->n : c->n));
    if (b) {
        int n = c->n < 0 ? 3 : c->n;
        do {
            struct hoja *h = (struct hoja *)&b[c->tam];
            h->dato = b; h->antes = 0; h->mas = c->libres; c->libres = h;
            b += c->por;
        } while (--n);
    }
    return c->libres != 0;
}
static struct hoja *nueva(struct cache *c) {
    struct hoja *h;
    if (c->libres || (c->hojas == 0 && inicia(c))) { h = c->libres; c->libres = h->mas; h->mas = 0; } else {
        char *b = reserva(c->por);
        if (b == 0) return 0;
        h = (struct hoja *)&b[c->tam]; h->dato = b; h->antes = 0;
    }
    c->reciclables++;
    return h;
}
static F struct hoja *segunda(struct cache *c, unsigned k, int crea) {
    if (crea == 1 && c->reciclables > 6) return 0;
    struct hoja *h = nueva(c);
    if (h) { unsigned q = k % 4; c->hojas++; h->k = k; h->sig = c->cubos[q]; h->de = c; h->antes = 0; memset(h->dato, 0, 8); c->cubos[q] = h; }
    return h;
}
static void *pide(struct cache *c, unsigned k, int crea) {
    struct hoja *h = c->cubos[k % 4];
    while (h && h->k != k) h = h->sig;
    if (h) { if (h->antes) { h->antes->despues = h->despues; h->antes = 0; c->reciclables--; } return h; }
    return crea ? segunda(c, k, crea) : 0;
}
static double media(const double *v, int n) { double s = 0; for (int k = 0; k < n; k++) s += v[k]; return n ? s / n : -1; }
static int suelta(struct cache *c, void *p) { struct hoja *h = p; if (!h) return -3; h->antes = h; h->despues = h; return (int)--c->reciclables; }
static float mitad(float x) { return x * 0.5f; }
struct metodos m = { pide, media, suelta, mitad };
int main(void) {
    struct hoja *cubos[4] = { 0 };
    struct cache c = { 0, cubos, 0, 64, 5, 64 + sizeof(struct hoja), 0, 0 };
    struct metodos *volatile q = &m;
    for (unsigned k = 0; k < 9; k++) { struct hoja *h = q->pide(&c, k, 1 + (k & 1)); printf("%d %u\n", h != 0, h ? h->k : 99); if (k % 3 == 0) printf("%d\n", q->suelta(&c, h)); }
    for (unsigned k = 0; k < 9; k++) { struct hoja *h = q->pide(&c, k, 0); printf("%u ", h ? h->k : 77); }
    double v[] = { 1, 2.5, 4 };
    printf("\n%.3f %.3f %.2f %d\n", q->media(v, 3), q->media(v, 0), q->mitad(3), q->suelta(&c, 0));
    return 0;
}
