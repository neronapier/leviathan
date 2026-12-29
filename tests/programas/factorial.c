#include <stdio.h>
#define D 200
static unsigned char d[D];
static int n = 1;
static void por(int k) {
    int a = 0;
    for (int i = 0; i < n; i++) { a += d[i] * k; d[i] = a % 10; a /= 10; }
    while (a && n < D) { d[n++] = a % 10; a /= 10; }
}
int main(void) {
    d[0] = 1;
    for (int k = 2; k <= 60; k++) por(k);
    printf("60! = ");
    for (int i = n - 1; i >= 0; i--) putchar('0' + d[i]);
    printf("\n%d cifras\n", n);
    return 0;
}
