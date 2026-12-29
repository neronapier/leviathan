#include <stdio.h>
struct nodo { const char *nombre; const struct nodo *izq, *der; int valor; };
static const struct nodo h1 = {"uno", 0, 0, 1}, h2 = {"dos", 0, 0, 2}, h4 = {"cuatro", 0, 0, 4};
static const struct nodo r1 = {"rama", &h1, &h2, 10};
static struct nodo raiz = {"raiz", &r1, &h4, 100};
static int visitas;
static int recorrer(const struct nodo *n, int prof) {
    if (!n) return 0;
    visitas++;
    printf("%*s%s=%d\n", prof * 2, "", n->nombre, n->valor);
    return n->valor + recorrer(n->izq, prof + 1) + recorrer(n->der, prof + 1);
}
int main(void) {
    int s = recorrer(&raiz, 0);
    raiz.der = 0; raiz.valor = -1;
    s += recorrer(&raiz, 1);
    printf("%d en %d visitas\n", s, visitas);
    return 0;
}
