#include <stdio.h>
static int v[] = {42, -7, 13, 0, 99, 5, -31, 8, 77, 21};
#define N (int)(sizeof v / sizeof *v)
static void burbuja(int *a, int n) {
    for (int i = 0; i < n; i++)
        for (int j = 0; j + 1 < n - i; j++)
            if (a[j] > a[j + 1]) { int t = a[j]; a[j] = a[j + 1]; a[j + 1] = t; }
}
int main(void) {
    burbuja(v, N);
    long s = 0;
    for (int i = 0; i < N; i++) { printf("%d ", v[i]); s += v[i]; }
    printf("| suma %ld\n", s);
    return 0;
}
