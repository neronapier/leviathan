// Nombres que se comparan por su dirección, y reales que sin optimizar se devuelven pasando por el registro de los enteros.
#include <stdio.h>
#include <stdlib.h>
#define F __attribute__((noinline, noclone))
static const char primero[] = "primero", ultimo[] = "ultimo", otro[] = "otro";
struct orden { const char *nombre; int k; } ordenes[] = { { primero, 4 }, { ultimo, 7 }, { otro, 9 }, { "primero", 11 } };
F int clase(const struct orden *o) { if (o->nombre == primero) return 1; if (o->nombre == ultimo || o->nombre == otro) return o->k; return -1; }
F int cuenta(const struct orden *o, int n) { int c = 0; for (int k = 0; k < n; k++) c += o[k].nombre != primero ? k : 100; return c; }
struct celda { union { double r; long i; } u; char *t; unsigned short f; };
F int lee(const char *s, double *r) { char *f; *r = strtod(s, &f); return *f == 0; }
F __attribute__((optimize("stack-protector-all"))) double de_texto(struct celda *c) { double v = 0; lee(c->t, &v); return v; }
F double valor(struct celda *c) { if (c->f & 8) return c->u.r; else if (c->f & 36) return (double)c->u.i; else if (c->f & 18) return de_texto(c); else return 0.0; }
F void a_real(struct celda *c) { c->u.r = valor(c); c->f = 8; }
// Al revés: los bits de un real, que sin optimizar quedan también en el registro de los reales.
F long bits(double x) { union { double r; long i; } u; u.r = x; return u.i; }
F long de_numero(double x) { return bits(x); }
F long bits_del_doble(double x) { union { double r; long i; } u; u.r = x * 2; return u.i; }
// Un hueco que se reconoce porque apunta a un sitio fijo de un texto.
struct ventana { const char *sig, *base; unsigned n; };
static const char lleno[] = "..final";
F void vacia(struct ventana *v, int k) { if (k) { v->base = lleno; v->sig = lleno + 2; } v->n = (unsigned)(v->sig - v->base); }
// El hueco va justo detrás de un texto, donde empieza el siguiente; la distancia, ya calculada o no.
F void tras(struct ventana *v) { v->base = " "; v->sig = v->base + 2; v->n = 2; }
F void tras_o_igual(struct ventana *v, int k) { if (k) { v->base = " "; v->sig = v->base + 2; } v->n = (unsigned)(v->sig - v->base); }
F const char *siguiente(int k) { return k ? "siguiente" : "tercero"; }
F long hueco(struct ventana *v) { return v->sig - v->base; }
int main(void) {
    struct ventana w = { ordenes[0].nombre, ordenes[0].nombre, 9 };
    for (int k = 0; k < 2; k++) { vacia(&w, k); printf("%u %s %d\n", w.n, w.sig, (int)(w.sig - w.base)); }
    for (int k = 0; k < 4; k++) printf("%s %d\n", ordenes[k].nombre, clase(ordenes + k));
    printf("%d\n", cuenta(ordenes, 4));
    struct celda c[4] = { { { .r = 2.5 }, 0, 8 }, { { .i = -7 }, 0, 4 }, { { .i = 0 }, "5.75", 2 }, { { .i = 3 }, 0, 1 } };
    for (int k = 0; k < 4; k++) { double v = valor(c + k); a_real(c + k); printf("%.3f %.3f\n", v, c[k].u.r); }
    tras(&w); printf("%u %ld\n", w.n, hueco(&w));
    w.sig = w.base; tras_o_igual(&w, 0); printf("%u %ld\n", w.n, hueco(&w)); tras_o_igual(&w, 1); printf("%u %ld %s %s\n", w.n, hueco(&w), siguiente(0), siguiente(1));
    printf("%lx %lx %lx\n", bits(2.5), de_numero(-7.25), bits_del_doble(1.5));
    return 0;
}
