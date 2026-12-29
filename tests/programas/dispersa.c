#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct par { char clave[16]; int valor; struct par *sig; };
static struct par *cubos[17];
static unsigned dispersar(const char *s) { unsigned h = 5381; while (*s) h = h * 33 + (unsigned char)*s++; return h % 17; }
static int *buscar(const char *c) {
    unsigned h = dispersar(c);
    for (struct par *p = cubos[h]; p; p = p->sig) if (!strcmp(p->clave, c)) return &p->valor;
    struct par *p = calloc(1, sizeof *p);
    strncpy(p->clave, c, sizeof p->clave - 1);
    p->sig = cubos[h]; cubos[h] = p;
    return &p->valor;
}
int main(void) {
    static const char *const f[] = {"pera", "manzana", "uva", "pera", "kiwi", "uva", "pera", "mora"};
    for (size_t i = 0; i < sizeof f / sizeof *f; i++) *buscar(f[i]) += (int)i + 1;
    for (int h = 0; h < 17; h++) for (struct par *p = cubos[h]; p; p = p->sig) printf("%2d %-8s %d\n", h, p->clave, p->valor);
    return 0;
}
