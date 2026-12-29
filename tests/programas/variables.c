#include <stdarg.h>
#include <stdio.h>
static int sumar(int n, ...) { va_list a; va_start(a, n); int s = 0; while (n--) s += va_arg(a, int); va_end(a); return s; }
static void anotar(const char *f, ...) { char b[80]; va_list a; va_start(a, f); vsnprintf(b, sizeof b, f, a); va_end(a); printf("<%s>\n", b); }
int main(void) {
    printf("%d %d\n", sumar(3, 1, 2, 3), sumar(8, 1, 2, 3, 4, 5, 6, 7, 8));
    anotar("%s %d %.2f", "mezcla", 5, 2.5);
    return 0;
}
