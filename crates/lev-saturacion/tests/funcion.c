/* Modismos dentro de funciones enteras, y código corriente que no debe tocarse. */
typedef unsigned u32; typedef unsigned long u64;
u32 decimas(u32 x) { return x / 10; }
int reloj(int *p, int t) { int m = t / 60000; p[0] = t % 60000; p[1] = m % 60; p[2] = m / 60; return m; }
int ramas(int *p, int x) { if (*p) { *p = x / 7; return x % 7; } p[1] = x / 7 + 1; return x; }
long fase(long a, int c) { long r = a; if (c > 3) r = a / 1000; return r * 2 + c; }
u64 enmascara(u64 x, u64 y) { return (x ^ y) + 2 * (x & y); }
u32 mba(u32 x, u32 y) { return (x | y) + (x & y) - (~x & y); }
int corriente(int *p, int a, int b) { int t = p[0] + a * 4; p[1] = t & b; return t > b ? t - b : (t | 1); }
void copia(long *d, const long *s) { d[0] = s[1]; d[1] = s[0] + 8; }
int main(void) { return 0; }
