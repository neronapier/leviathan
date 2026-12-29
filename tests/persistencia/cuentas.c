/* Programa pequeño para probar lo guardado y las correcciones. Solo se analiza. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct cuenta { int64_t saldo; int32_t numero; int32_t movimientos; struct cuenta *sigue; double interes; };
struct cuenta *primera;
int64_t total = 7;
__attribute__((noinline)) struct cuenta *abrir(int32_t numero, int64_t saldo) {
    struct cuenta *c = malloc(sizeof *c);
    if (!c) return 0;
    c->saldo = saldo; c->numero = numero; c->movimientos = 0; c->interes = 0.5; c->sigue = primera;
    primera = c;
    return c;
}
__attribute__((noinline)) int64_t ingresar(struct cuenta *c, int64_t cuanto) {
    c->saldo += cuanto; c->movimientos++; total += cuanto;
    return c->saldo;
}
__attribute__((noinline)) int32_t mover(struct cuenta *a, struct cuenta *b, int64_t cuanto) {
    if (a->saldo < cuanto) return 0;
    ingresar(a, -cuanto); ingresar(b, cuanto);
    return 1;
}
__attribute__((noinline)) double rendir(const struct cuenta *c, double plazo) { return (double)c->saldo * c->interes * plazo; }
__attribute__((noinline)) int64_t mezclar(int64_t a, int64_t b) { return a * 31 + (b ^ (a >> 7)); }
__attribute__((noinline)) int64_t sumar(void) {
    int64_t s = 0;
    for (struct cuenta *c = primera; c; c = c->sigue) s = mezclar(s, c->saldo) + c->numero;
    return s;
}
int main(int argc, char **argv) {
    struct cuenta *a = abrir(argc, 100), *b = abrir(argc + 1, 50);
    if (!a || !b) return 1;
    mover(a, b, argc * 10);
    printf("%s %ld %ld %f\n", argv[0], (long)sumar(), (long)total, rendir(b, 2.0));
    return 0;
}
