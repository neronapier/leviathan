/* Todas las formas de `switch` que un compilador traduce de manera distinta: densos, dispersos, anidados, con rangos,
   con caída, sin defecto posible, con máscara, con signo, de 8 a 64 bits, intérpretes y saltos calculados.
   Cada función se llama con todos los valores de interés y se imprime un resumen de lo que hace. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#define F __attribute__((noinline, noclone))
static int traza[64], nt;
F static void anota(int x) { traza[nt++ & 63] = x; }
F static int mezcla(int a, int b) { return a * 31 + (b ^ a >> 3); }

F int denso(int x) { switch (x) { case 0: return 17; case 1: anota(4); return 3; case 2: return x * 9; case 3: anota(1); anota(2); return 8; case 4: return -5; case 5: return mezcla(x, 2); case 6: return 100; case 7: anota(9); return 1; default: return -1; } }
F int denso_desplazado(int x, int y) { switch (x) { case 100: return y + 1; case 101: return y * 2; case 102: return y - 7; case 103: anota(y); return 0; case 104: return y ^ 0x55; case 105: return y >> 2; case 106: return ~y; } return x; }
F int negativos(int x) { switch (x) { case -5: return 1; case -4: anota(3); return 2; case -3: return 30; case -2: anota(5); case -1: return 44; case 0: return 5; case 1: return 61; case 2: anota(7); return 7; default: return x + 1000; } }
F int disperso(int x) { switch (x) { case 1: return 10; case 17: anota(1); return 20; case 300: return 30; case 5000: return 40; case 70000: anota(2); return 50; case -9: return 60; case 1 << 30: return 70; default: return 0; } }
F int huecos(unsigned x) { switch (x) { case 0: anota(0); return 5; case 1: case 4: case 9: return 6; case 16: anota(16); return 7; case 25: case 26: case 27: return 8; case 30: return x + 3; case 31: anota(31); return 1; } return 9; }
F int rangos(int x) { switch (x) { case 'a' ... 'f': return x - 'a' + 10; case 'A' ... 'F': return x - 'A' + 10; case '0' ... '9': return x - '0'; case ' ': case '\t' ... '\r': anota(x); return -2; default: return -1; } }
F int caida(int x, int *p) { int r = 0; switch (x) { case 7: r += *p++; case 6: r += *p++; case 5: r ^= *p++; case 4: r += *p++; case 3: r -= *p++; case 2: r += *p++; case 1: r ^= *p; } return r; }
F int mascara(unsigned x) { switch (x & 7) { case 0: return 3; case 1: anota(1); return 1; case 2: return 4; case 3: anota(8); return 1; case 4: return 5; case 5: return 9; case 6: return 2; case 7: anota(3); return 6; } __builtin_unreachable(); }
F int imposible(int x) { switch (x) { case 5: anota(5); return 1; case 6: return 12; case 7: anota(6); return 3; case 8: return 45; case 9: anota(3); return 5; case 10: return 66; default: __builtin_unreachable(); } }
F int campo(uint32_t w) { switch (w >> 26) { case 0: return 1; case 2: case 3: return 2; case 4: anota(4); return 3; case 5: return 9; case 6: anota(2); return 4; case 8: return 7; case 9: return 77; case 12: anota(12); return 5; case 13: return 6; case 35: return 8; case 43: return 0; default: return w & 63; } }
F int de_8(uint8_t x) { switch (x) { case 0: return 1; case 1: anota(1); return 4; case 2: return 9; case 3: return 16; case 4: anota(2); return 25; case 5: return 36; case 254: return 49; case 255: anota(3); return 64; } return 0; }
F int de_16(int16_t x) { switch (x) { case -3: return 1; case -2: return 5; case -1: anota(1); return 2; case 0: return 77; case 1: anota(4); return 3; case 2: return 78; case 3: return 79; } return x; }
F int de_64(int64_t x) { switch (x) { case 0x100000000: return 1; case 0x100000001: anota(1); return 7; case 0x100000002: return 5; case 0x100000003: return 2; case 0x100000004: anota(2); return 3; case 0x100000005: return 8; case 0: return 4; } return 6; }
F const char *textos(int x) { switch (x) { case 0: return "cero"; case 1: return "uno"; case 2: return "dos"; case 3: return "tres"; case 4: return "cuatro"; case 5: return "cinco"; case 6: return "seis"; } return "otro"; }
F double reales(int x) { switch (x) { case 0: return 1.5; case 1: return -2.25; case 2: return 1e30; case 3: return 0.1; case 4: return 7; case 5: return -0.0; } return 3.25; }
F int anidado(int a, int b) { switch (a) { case 0: switch (b) { case 0: return 1; case 1: anota(1); return 2; case 2: return 8; case 3: return 3; case 4: anota(8); return 9; case 5: return 11; default: return 4; } case 1: return b; case 2: switch (b & 3) { case 0: return 50; case 1: anota(2); return 60; case 2: return 7; default: return 80; } case 3: anota(b); return 5; case 4: return a * b; case 5: return b - a; default: return -9; } }
F int seguidos(int a, int b) { int r; switch (a) { case 0: r = 5; break; case 1: r = b; break; case 2: anota(2); r = 9; break; case 3: r = -b; break; case 4: r = 11; break; case 5: anota(7); r = 0; break; default: r = 1; } switch (b) { case 0: return r; case 1: return r * 3; case 2: anota(r); return 6; case 3: return r << 2; case 4: return r - 100; case 5: anota(1); return 2; } return -r; }
struct nodo { uint8_t clase, orden; short n; struct nodo *a, *b; int v; };
F int evalua(const struct nodo *n) { switch (n->clase) { case 0: return n->v; case 1: return evalua(n->a) + evalua(n->b); case 2: return evalua(n->a) - evalua(n->b); case 3: return evalua(n->a) * evalua(n->b); case 4: return -evalua(n->a); case 5: { int d = evalua(n->b); return d ? evalua(n->a) / d : -1; } case 6: return evalua(n->a) ? evalua(n->b) : n->v; case 7: anota(n->orden); return n->n; } return 0; }
F int maquina(const uint8_t *p, int n) { int a = n, b = 1, pasos = 0; for (;;) { if (++pasos > 200) return -7; switch (*p++) { case 0: return a; case 1: a += b; break; case 2: b = *p++; break; case 3: a -= b; continue; case 4: if (a > 0) p -= *p; else p++; break; case 5: { int t = a; a = b; b = t; break; } case 6: a *= b; break; case 7: anota(a); break; case 8: a = b ? a % b : 0; break; case 9: a <<= b & 7; break; case 10: b++; break; default: return -p[-1]; } } }
F int maquina_enlazada(const uint8_t *p, int a) { static const void *const t[] = { &&fin, &&suma, &&resta, &&dobla, &&anotar, &&salta, &&niega, &&fin }; int pasos = 0;
#define SIG if (++pasos > 100) return -3; goto *t[*p++ & 7]
    SIG; suma: a += *p++; SIG; resta: a -= *p++; SIG; dobla: a *= 2; SIG; anotar: anota(a); SIG; salta: if (a & 1) p++; SIG; niega: a = ~a; SIG; fin: return a; }
F int palabras(uint32_t w, int a) { static const void *const t[] = { &&c0, &&c1, &&c2, &&c3, &&c4 }; unsigned k = w & 0x7f; if (k > 4) return -1; goto *t[k]; c0: return a; c1: return a + (w >> 7 & 255); c2: anota(w >> 8); return 2; c3: return a - (int)(w >> 16); c4: return a ^ (int)w; }
F int estado(const char *s) { enum { INI, SGN, ENT, PUN, FRA, EXP, ESG, EDI, MAL } e = INI; for (; *s; s++) switch (e) { case INI: e = *s == '-' || *s == '+' ? SGN : *s >= '0' && *s <= '9' ? ENT : *s == '.' ? PUN : MAL; break; case SGN: e = *s >= '0' && *s <= '9' ? ENT : *s == '.' ? PUN : MAL; break; case ENT: if (*s >= '0' && *s <= '9') break; e = *s == '.' ? FRA : *s == 'e' ? EXP : MAL; break; case PUN: e = *s >= '0' && *s <= '9' ? FRA : MAL; break; case FRA: if (*s >= '0' && *s <= '9') break; e = *s == 'e' ? EXP : MAL; break; case EXP: e = *s == '-' || *s == '+' ? ESG : *s >= '0' && *s <= '9' ? EDI : MAL; break; case ESG: case EDI: e = *s >= '0' && *s <= '9' ? EDI : MAL; break; case MAL: return -1; } return e; }
F int en_memoria(int *p, int k) { switch (p[k]) { case 1: p[k] = 5; return p[0]; case 2: p[0]++; return p[k]; case 3: anota(p[1]); p[1] = 0; return 3; case 4: return p[0] + p[1]; case 5: p[k]--; return 12; case 6: return p[k] * k; case 7: p[k] = -p[k]; anota(1); return 1; } p[k] = 0; return -1; }
F long mucho(int x, long a, long b, long c) { switch (x) { case 0: return a + b; case 1: return a - b; case 2: return a * c; case 3: return a & b; case 4: return a | c; case 5: return a ^ b; case 6: return a << (c & 31); case 7: return a >> (b & 31); case 8: return a < b; case 9: return a == c; case 10: return b ? a / b : 0; case 11: return b ? a % b : 0; case 12: return -a; case 13: return ~a; case 14: return a > b ? a : b; case 15: return a < c ? a : c; case 16: anota(a); return 0; case 17: anota(b); return a; case 18: return a + b * c; case 19: return (a + b) * c; case 20: return !a; case 21: return a != b; case 22: return (int)a; case 23: return (short)a; case 24: return (signed char)a; case 25: return (unsigned char)b; case 26: return (unsigned short)b; case 27: return (unsigned)b; default: return x; } }

static unsigned long h;
static void mete(long x) { h = (h ^ (unsigned long)x) * 1099511628211ul; }
static void cierra(const char *n) { for (int i = 0; i < 64; i++) mete(traza[i]), traza[i] = 0; mete(nt); nt = 0; printf("%s %016lx\n", n, h); h = 14695981039346656037ul; }
#define UNO(f, ini, fin) for (long x = ini; x <= fin; x++) mete(f(x)); cierra(#f)
int main(void)
{
    h = 14695981039346656037ul;
    UNO(denso, -20, 40); UNO(negativos, -30, 30); UNO(huecos, -5, 70); UNO(rangos, -3, 300); UNO(mascara, -40, 300); UNO(imposible, 5, 10); UNO(de_8, 0, 255); UNO(de_16, -300, 300);
    for (int x = 90; x < 120; x++) for (int y = -9; y < 9; y++) mete(denso_desplazado(x, y)); cierra("denso_desplazado");
    static const int raros[] = { 1, 17, 300, 5000, 70000, -9, 1 << 30, 0, 2, 16, 299, 301, 4999, 69999, -10, -8, 1 << 31, 0x7fffffff };
    for (unsigned i = 0; i < sizeof raros / 4; i++) mete(disperso(raros[i])); cierra("disperso");
    int v[9] = { 3, 14, 15, 92, 65, 35, 89, 79, 32 };
    for (int x = -3; x < 12; x++) mete(caida(x, v)); cierra("caida");
    for (unsigned k = 0; k < 64; k++) mete(campo(k << 26 | 1234567 % (k + 1))); cierra("campo");
    for (long x = -3; x < 10; x++) mete(de_64(x)), mete(de_64(0x100000000 + x)), mete(de_64(0x200000000 + x)); cierra("de_64");
    for (int x = -3; x < 12; x++) for (const char *s = textos(x); *s; s++) mete(*s); cierra("textos");
    for (int x = -3; x < 12; x++) { double d = reales(x); long b; memcpy(&b, &d, 8); mete(b); } cierra("reales");
    for (int a = -2; a < 9; a++) for (int b = -3; b < 9; b++) mete(anidado(a, b)); cierra("anidado");
    for (int a = -2; a < 9; a++) for (int b = -3; b < 9; b++) mete(seguidos(a, b)); cierra("seguidos");
    struct nodo n[40];
    for (int i = 0; i < 40; i++) n[i] = (struct nodo){ i < 6 ? 0 : i * 7 % 10, i, i * 3, &n[i ? (i * 5 + 1) % i : 0], &n[i ? (i * 3 + 2) % i : 0], i * i - 9 };
    for (int i = 0; i < 40; i++) mete(evalua(&n[i])); cierra("evalua");
    for (int s = 0; s < 400; s++) { uint8_t p[40]; for (int i = 0; i < 40; i++) p[i] = (uint8_t)((s * 97 + i * i * 13 + (s * i >> 2)) % 11); p[39] = 0; for (int i = 0; i < 40; i++) if (p[i] == 4) p[i] = 7; mete(maquina(p, s % 17)); p[5] = 77; mete(maquina(p, s % 5)); } cierra("maquina");
    static const uint8_t bucle[] = { 2, 1, 6, 7, 3, 4, 3, 0 }; for (int k = 0; k < 20; k++) mete(maquina(bucle, k)); cierra("maquina_bucle");
    for (int s = 0; s < 400; s++) { uint8_t p[200]; for (int i = 0; i < 200; i++) p[i] = (uint8_t)(s * 31 + i * 7 + (i * s >> 3)); mete(maquina_enlazada(p, s)); } cierra("maquina_enlazada");
    for (unsigned k = 0; k < 140; k++) mete(palabras(k | k * 77777 << 7, k)); cierra("palabras");
    static const char *const num[] = { "", "1", "-1", "+.5", ".", "1.", "1.5e3", "1e", "1e-", "1e-7", "x", "1x", "--", "12345.678e+10", "1e5x9", ".e", "-.7e1" };
    for (unsigned i = 0; i < sizeof num / 8; i++) mete(estado(num[i])); cierra("estado");
    for (int x = -2; x < 11; x++) for (int k = 0; k < 4; k++) { int p[4] = { 4, 7, 1, 2 }; p[k] = x; mete(en_memoria(p, k)); for (int i = 0; i < 4; i++) mete(p[i]); } cierra("en_memoria");
    for (int x = -3; x < 32; x++) for (int k = 0; k < 12; k++) mete(mucho(x, k * 77777777777 - 200000000000, k * k - 30, 9 - k)); cierra("mucho");
    return 0;
}
