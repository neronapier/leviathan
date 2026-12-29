/* Muestra propia para `compilado.rs`: mezclas de enteros y flotantes, tipos estrechos, tablas y llamadas. */
#include <stdint.h>
#include <string.h>
double mide(double x, int k) { return x * k + 0.5; }
int cuenta(int a, double b, unsigned char c) { return a + (int)b - c; }
double por_llamada(double *v, int n) { return mide(v[0], n) - mide(v[1], n + 1); }
int cruza(double *v, int *w) { return cuenta(w[0], v[0], (unsigned char)w[1]) + cuenta(w[1], v[1], 7); }
uint64_t bits(double x) { uint64_t r; memcpy(&r, &x, 8); return r >> 52; }
int negativo(double x) { int64_t r; memcpy(&r, &x, 8); return r < 0; }
float media(float *v, int n) { float s = 0; for (int i = 0; i < (n & 7); i++) s += v[i]; return s / 8; }
int estrecho(unsigned char *p) { switch (*p) { case 158: return 3; case 159: return 9; case 200: return 4; case 201: return 11; case 202: return 1; case 7: return 2; } return 0; }
int con_signo(signed char *p, unsigned short *q) { return *p < *q ? *p * *q : *p - *q; }
void copia(double *d, int *e, unsigned *u) { d[0] = e[0]; d[1] = u[0]; e[1] = d[2] > 100 || !(d[2] > -100) ? 0 : (int)d[2]; }
long mayor(long a, long b, long c) { return a > b ? a > c ? a : c : b > c ? b : c; }
uint32_t gira(uint32_t x, int k) { return x << (k & 31) | x >> (-k & 31); }
int (*volatile externa)(int, double);
int indirecta(double x, int k) { return externa(k, x) + 1; }
unsigned divide(unsigned a, unsigned char b) { return a / (b | 1) + a % 10; }
int main(int c, char **v) { return cuenta(c, c, c) + negativo(c); }
