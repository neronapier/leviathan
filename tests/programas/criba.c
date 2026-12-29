#include <stdio.h>
#include <string.h>
#define M 2000
static unsigned char compuesto[M];
static int cuantos;
int main(void) {
    for (int i = 2; i < M; i++) {
        if (compuesto[i]) continue;
        cuantos++;
        for (int j = i * i; j < M; j += i) compuesto[j] = 1;
    }
    int ultimo = 0;
    for (int i = M - 1; i > 1 && !ultimo; i--) if (!compuesto[i]) ultimo = i;
    printf("%d primos; el mayor es %d\n", cuantos, ultimo);
    memset(compuesto, 7, 10);
    printf("%d\n", compuesto[9] + compuesto[10]);
    return 0;
}
