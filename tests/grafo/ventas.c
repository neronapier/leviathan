/* Programa del que se conoce la verdad: lo que llama, lee, escribe y cita cada función está dicho en tests/grafo.rs.
   Solo se analiza. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NI __attribute__((noinline, noclone, noipa))

struct venta { long codigo; int unidades; int descuento; double precio; struct venta *otra; char cliente[24]; };

volatile int abiertas;
long total_codigos;
double tarifa = 1.18;
int escalones[8] = { 1, 2, 3, 5, 8, 13, 21, 34 };

NI struct venta *nueva(long codigo, int unidades) {
    struct venta *v = malloc(sizeof *v);
    if (!v) { puts("sin memoria para la venta"); exit(3); }
    v->codigo = codigo;
    v->unidades = unidades;
    v->descuento = 0;
    v->precio = 2.5;
    v->otra = 0;
    strcpy(v->cliente, "Gonzales Alberto");
    abiertas++;
    return v;
}
NI double importe(struct venta *v) { return v->unidades * v->precio * tarifa; }
NI void rebajar(struct venta *v, int n) { v->descuento = n + escalones[n & 7]; }
NI long sumar(struct venta *v) {
    long s = 0;
    for (; v; v = v->otra) s += v->codigo + v->unidades;
    total_codigos = s;
    return s;
}
NI int por_codigo(const void *a, const void *b) { long x = *(const long *)a, y = *(const long *)b; return x < y ? -1 : x > y; }
NI long profundo(long n) { return n < 2 ? n : profundo(n - 1) + 3 * profundo(n - 2); }
NI int doble(int x) { return x * 2 + abiertas; }
NI int triple(int x) { return x * 3 - abiertas; }
int (*const operaciones[4])(int) = { doble, triple, doble, triple };
NI int aplicar(int k, int x) { return operaciones[k & 3](x); }
NI void informar(struct venta *v) {
    printf("importe de la venta: %.2f\n", importe(v));
    printf("codigos sumados: %ld\n", sumar(v));
}
int main(int argc, char **argv) {
    long orden[4] = { 40, 10, argc, 20 };
    struct venta *a = nueva(argc * 7, 3), *b = nueva(8, argc);
    a->otra = b;
    rebajar(a, argc);
    informar(a);
    qsort(orden, 4, sizeof orden[0], por_codigo);
    printf("orden final: %ld %ld %d\n", orden[0], profundo(argc + 5), aplicar(argc, 9));
    return 0;
}
