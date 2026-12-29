#include <errno.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
static _Thread_local int propio = 5;
static jmp_buf vuelta;
static void saltar(int n) { propio += n; longjmp(vuelta, n); }
int main(void) {
    int r = setjmp(vuelta);
    if (!r) saltar(3);
    errno = 0;
    long v = strtol("99999999999999999999", NULL, 10);
    printf("%d %d %d %d\n", r, propio, errno == ERANGE, v > 0);
    return 0;
}
