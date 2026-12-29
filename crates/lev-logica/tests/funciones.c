/* Todas deben poder demostrarse salvo las `no_`. */
typedef unsigned char u8; typedef unsigned short u16; typedef unsigned u32; typedef unsigned long u64;
int suma(int a, int b) { return a + 2 * b - 7; }
int maximo(int a, int b) { return a > b ? a : b; }
int signo(long x) { return x < 0 ? -1 : x > 0; }
u32 decimas(u32 x) { return x / 10; }
int resto_s(int x) { return x % 7; }
long divide(long a, long b) { return b ? a / b : 0; }
u32 mezcla(u32 h, u8 c) { h ^= c; h *= 16777619u; return (h << 13) | (h >> 19); }
struct nodo { long dato; struct nodo *sig, *ant; };
void enlaza(struct nodo *l, struct nodo *n) { n->sig = l->sig; n->ant = l; l->sig->ant = n; l->sig = n; }
void cambia(int *a, int *b) { int t = *a; *a = *b; *b = t; }
void partes(u8 *p, u32 v) { p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24; }
u32 une(const u8 *p) { return p[0] | p[1] << 8 | p[2] << 16 | (u32)p[3] << 24; }
int clase(int c) { if (c >= '0' && c <= '9') return 1; if (c == '_' || (c | 32) >= 'a' && (c | 32) <= 'z') return 2; return 0; }
int vario(int k, int x) { switch (k) { case 1: return x + 1; case 5: return x * 3; case 9: x ^= 4; case 77: return x - 2; default: return 0; } }
void satura(short *p, int v) { if (v > 32767) v = 32767; if (v < -32768) v = -32768; *p = v; }
int busca(const int *t, long i) { return i >= 0 && i < 8 && t[i] > 3 ? t[i] : -1; }
double media(double a, double b) { return (a + b) / 2; }
long muchos(long a, long b, long c, long d, long e, long f, long g, int h) { return a - b + c - d + e - f + g * h; }
int local(int i, int a, int b) { volatile int v[4] = { a, b, a ^ b, 9 }; return v[i & 3]; }
u64 alta(u64 a, u64 b) { return (unsigned __int128)a * b >> 64; }
int bits(u32 x) { return __builtin_popcount(x) + (x ? __builtin_ctz(x) : 32); }
int largo(const char *s) { int n = 0; while (*s++) n++; return n; }
int fuera(int x) { __asm__(""); return x; }
void repone(volatile long *p) { *p = *p; }
/* Fallan con cualquier entrada: no hay nada que demostrar. */
int no_nula(int x) { return *(volatile int *)0 + x; }
int no_entre_cero(int x) { int z = 0; __asm__("" : "+r"(z)); z = 0; return x / z; }
void no_trampa(void) { __builtin_trap(); }
/* Con una trampa propia, sí. */
int trampa_a_veces(int x) { if (x > 5) __builtin_trap(); return x + 1; }
/* Llamadas. */
int llama(int x) { return fuera(x) + 1; }
int dos(int a, int b) { int x = fuera(a); return x - fuera(b) * 2; }
long global;
int con_memoria(long *p, int x) { p[0] = x; global += x; int r = fuera(x); p[1] = global; return r + (int)p[0]; }
int quiza(int x, int y) { if (x > 3) y = fuera(y + 1); return y * 2; }
int final(int x) { return fuera(x * 3); }
int final_si(int x) { if (x < 0) return 7; global = x; return fuera(-x); }
void relleno(int *p, int n) { __asm__(""); p[0] = n; p[1] = n + 1; }
int en_pila(int n) { int v[2]; relleno(v, n); return v[0] * v[1]; }
int por_puntero(int (*f)(int, long), int x) { return f(x, 5) ^ x; }
long siete(long a, long b, long c, long d, long e, long f, long g) { __asm__(""); return a - g; }
long pasa_siete(long x) { return siete(x, 1, 2, 3, 4, 5, x * 9) + x; }
/* Bucles. */
int suma_n(const int *v, int n) { int s = 0; for (int i = 0; i < n; i++) s += v[i]; return s; }
void copia(char *d, const char *s, long n) { while (n-- > 0) *d++ = *s++; }
u32 mcd(u32 a, u32 b) { while (b) { u32 t = a % b; a = b; b = t; } return a; }
int primero(const int *v, int n, int x) { for (int i = 0; i < n; i++) if (v[i] == x) return i; return -1; }
u32 hash(const u8 *p) { u32 h = 2166136261u; for (; *p; p++) { if (*p == ' ') continue; h = (h ^ *p) * 16777619u; } return h; }
void anidado(int *m, int f, int c) { for (int i = 0; i < f; i++) for (int j = 0; j < c; j++) m[i * c + j] = i ^ j; }
struct nodo *ultimo(struct nodo *l) { while (l->sig) l = l->sig; return l; }
int bucle_llama(int n) { int s = 0; for (int i = 0; i < n; i++) s ^= fuera(i); return s; }
void espera(volatile int *p) { while (*p) ; }
#ifdef __MINGW32__
void __main(void) {}
#endif
int main(void) { return 0; }
