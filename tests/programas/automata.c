#include <stdio.h>
enum estado { INICIO, NUMERO, PALABRA, SIMBOLO };
static const char *const nombres[] = {"inicio", "numero", "palabra", "simbolo"};
static const char *entradas[] = {"x1 = 42 + beta7;", "", "(a*b)-300", NULL};
static enum estado clase(char c) {
    if (c >= '0' && c <= '9') return NUMERO;
    if ((c | 32) >= 'a' && (c | 32) <= 'z') return PALABRA;
    return c == ' ' ? INICIO : SIMBOLO;
}
int main(void) {
    int total[4] = {0};
    for (const char **e = entradas; *e; e++) {
        enum estado s = INICIO;
        for (const char *p = *e; *p; p++) {
            enum estado n = clase(*p);
            if (n == NUMERO && s == PALABRA) n = PALABRA;
            if (n != s || n == SIMBOLO) { if (n != INICIO) { total[n]++; printf("[%s]", nombres[n]); } s = n; }
            if (n != INICIO) putchar(*p);
        }
        putchar('\n');
    }
    for (int i = 1; i < 4; i++) printf("%s: %d\n", nombres[i], total[i]);
    return 0;
}
