#include <stdio.h>
typedef long (*oper)(long, long);
static long suma(long a, long b) { return a + b; }
static long resta(long a, long b) { return a - b; }
static long mult(long a, long b) { return a * b; }
static long divi(long a, long b) { return b ? a / b : 0; }
static const struct { char s; oper f; const char *n; } tabla[] = {{'+', suma, "suma"}, {'-', resta, "resta"}, {'*', mult, "producto"}, {'/', divi, "cociente"}};
static const char *clase(int c) {
    switch (c) {
    case 0: return "nada"; case 1: return "uno"; case 2: return "par primo"; case 3: return "impar";
    case 4: return "cuadrado"; case 5: return "mano"; case 6: return "perfecto"; case 7: return "suerte";
    default: return "otro";
    }
}
int main(void) {
    for (unsigned i = 0; i < sizeof tabla / sizeof *tabla; i++) printf("%s: 84 %c 7 = %ld\n", tabla[i].n, tabla[i].s, tabla[i].f(84, 7));
    for (int i = -1; i < 10; i++) printf("%d es %s\n", i, clase(i));
    return 0;
}
