#include <stdio.h>
#include <string.h>
static size_t rle(const unsigned char *e, size_t n, unsigned char *s) {
    size_t j = 0;
    for (size_t i = 0; i < n;) { size_t k = 1; while (i + k < n && k < 255 && e[i + k] == e[i]) k++; s[j++] = (unsigned char)k; s[j++] = e[i]; i += k; }
    return j;
}
static size_t desrle(const unsigned char *e, size_t n, unsigned char *s) { size_t j = 0; for (size_t i = 0; i + 1 < n; i += 2) { memset(s + j, e[i + 1], e[i]); j += e[i]; } return j; }
int main(void) {
    unsigned char a[600], b[1300], c[700];
    for (int i = 0; i < 600; i++) a[i] = i < 300 ? 'x' : (unsigned char)('a' + i / 40 % 5);
    size_t n = rle(a, 600, b), m = desrle(b, n, c);
    printf("%zu -> %zu -> %zu %s\n", (size_t)600, n, m, m == 600 && !memcmp(a, c, 600) ? "iguales" : "distintos");
    for (size_t i = 0; i < 6; i++) printf("%d%c ", b[2 * i], b[2 * i + 1]);
    putchar('\n');
    return 0;
}
