// Funciones de argumentos variables: propias y de la biblioteca, llamadas desde funciones que pasan sin tocarlo lo que
// recibieron. Datos ficticios.
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#define F __attribute__((noinline, noclone))
static char texto[256];
F void anota(int *n, const char *f, ...) { va_list a; va_start(a, f); ++*n; vsnprintf(texto, sizeof texto, f, a); va_end(a); puts(texto); }
F const char *clase(int *n, int k) { *n += k; return k & 1 ? "impar" : "par"; }
// `op` llega en el tercer registro y sigue ahí: solo se ve en quien llama.
F void falla(int *n, int k, const char *op) { anota(n, "no se puede %s un valor %s", op, clase(n, k)); }
F void falla_dos(int *n, int k, const char *op, const char *otro) { falla(n, k & 3 ? k : -k, k > 2 ? otro : op); }
F int exige(int *n, long v, const char *que) { if (v > 10) return 1; anota(n, "%s no vale: %ld", que, v); return 0; }
// Un formato propio, en el que el hueco es `$`: que no haya ningún `%` no quiere decir que no pida nada.
F void avisa(int *n, const char *f, ...) {
    va_list a; va_start(a, f); ++*n;
    for (; *f; f++) if (*f == '$') fputs(va_arg(a, const char *), stdout); else putchar(*f);
    va_end(a); putchar('\n');
}
F int positivo(int *n, long v, const char *que) { if (v > 0) return 1; avisa(n, "$ debe ser mayor que cero.", que); return 0; }
F int real(char *d, double x) { return snprintf(d, 64, "%.14g", x); }
F int mezcla(char *d, int a, double x, const char *s, double y, long b) { return snprintf(d, 128, "%d|%.3f|%s|%+.2e|%ld|%%|%*d", a, x, s, y, b, 7, a); }
F int muchos(char *d, int a, int b, int c, int e, int f, int g) { return sprintf(d, "%d %d %d %d %d %d %c", a, b, c, e, f, g, 'z'); }
F int lee(const char *s, int *a, double *x, char *t) { return sscanf(s, "%d %lf %7[^;];%*d", a, x, t); }
int main(void) {
    int n = 0, a = 0; double x = 0; char d[160], t[8] = "";
    falla(&n, 3, "sumar"); falla(&n, 4, "llamar"); falla_dos(&n, 5, "restar", "indexar"); falla_dos(&n, 1, "restar", "indexar");
    printf("%d %d\n", exige(&n, 3, "el saldo"), exige(&n, 30, "el importe"));
    printf("%d %d\n", positivo(&n, -3, "el saldo"), positivo(&n, 30, "el importe"));
    for (int k = 0; k < 4; k++) { int l = real(d, k * 1.37 - 2); printf("%d %s\n", l, d); }
    printf("%d ", mezcla(d, 42, 3.5, "Pérez Juan", -1234.5, 1L << 40)); puts(d);
    printf("%d ", muchos(d, 1, 2, 3, 4, 5, 6)); puts(d);
    printf("%d ", lee("17 2.25 Lima;9", &a, &x, t)); printf("%d %g %s %d\n", a, x, t, n);
    return 0;
}
