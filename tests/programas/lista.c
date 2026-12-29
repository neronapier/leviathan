#include <stdio.h>
#include <stdlib.h>
struct nodo { int dato; double peso; struct nodo *sig; };
static struct nodo *cabeza;
static void poner(int d) {
    struct nodo *n = malloc(sizeof *n);
    if (!n) exit(1);
    n->dato = d; n->peso = d * 0.5; n->sig = cabeza; cabeza = n;
}
static void invertir(void) {
    struct nodo *a = NULL;
    while (cabeza) { struct nodo *s = cabeza->sig; cabeza->sig = a; a = cabeza; cabeza = s; }
    cabeza = a;
}
int main(void) {
    for (int i = 0; i < 12; i++) poner(i * i - 5);
    invertir();
    double t = 0;
    for (struct nodo *n = cabeza; n; n = n->sig) { t += n->peso; printf("%d%s", n->dato, n->sig ? " -> " : "\n"); }
    printf("peso %.2f\n", t);
    while (cabeza) { struct nodo *s = cabeza->sig; free(cabeza); cabeza = s; }
    return 0;
}
