// Tablas cuyo índice sale de una variable que está en la pila, y tablas con entradas imposibles, que clang manda detrás de
// la función.
#include <stdio.h>
#define F __attribute__((noinline, noclone))
F int busca(const unsigned *c, int *pc, int r) { if (r == 3) *pc = -1; else *pc += r; return r == 9; }
F const char *nombre(const unsigned *c, int pc, int r, int *n) {
    if (busca(c, &pc, r)) return "propio";
    if (pc != -1) {
        unsigned i = c[pc];
        switch (i & 127) {
            case 11: *n = i >> 24; return i & 0x8000 ? "global" : "campo";
            case 12: { int otro = i >> 16 & 1; *n = busca(c, &otro, 1) + otro; return "indice"; }
            case 13: *n = 1; return "entero";
            case 14: *n = i >> 7 & 255; return "texto";
            case 20: *n = i >> 8; return "metodo";
        }
    }
    return 0;
}
F int barre(unsigned char *o, int *g) {
    switch (*o) {
        case 5: *g += o[1]; return 1 + o[2];
        case 6: for (int k = 1; k < 4; k++) *g ^= o[k] << k; return 3;
        case 7: *g -= 9; return o[3] * 2;
        case 8: *g = -*g; return 8;
        case 9: *g <<= 1; return o[1] + o[2];
        case 38: *g |= 5; return 38;
        default: __builtin_unreachable();
    }
}
F int vecina(const char *s, int inv, int *g) { int n = 0; for (; *s; s++) n = n * 31 + *s; *g += inv ? n : -n; printf("vecina %d\n", *g); return n; }
int main(void) {
    unsigned c[] = { 11 | 7u << 24, 11 | 0x8000 | 9u << 24, 12 | 1 << 16, 13, 14 | 77 << 7, 15, 16, 19, 20 | 5 << 8, 21, 10, 0 };
    for (int k = 0; k < 12; k++) for (int r = 0; r < 4; r += 3) { int n = -1; const char *s = nombre(c, k, r, &n); printf("%s %d\n", s ? s : "nada", n); }
    int n = 0; printf("%s\n", nombre(c, 0, 9, &n));
    unsigned char o[] = { 5, 6, 7, 8, 9, 38 };
    int g = 3;
    for (int k = 0; k < 6; k++) { unsigned char x[] = { o[k], 11, 22, 33 }; printf("%d", barre(x, &g)); printf(" %d\n", g); }
    return vecina("fin", 1, &g) == 0;
}
