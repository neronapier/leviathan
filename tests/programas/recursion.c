#include <stdio.h>
static int movs;
static unsigned long fib(unsigned n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
static unsigned ack(unsigned m, unsigned n) { return m == 0 ? n + 1 : n == 0 ? ack(m - 1, 1) : ack(m - 1, ack(m, n - 1)); }
static void hanoi(int n, char a, char b, char c) {
    if (!n) return;
    hanoi(n - 1, a, c, b);
    if (movs++ < 5) printf("%c->%c ", a, c);
    hanoi(n - 1, b, a, c);
}
int main(void) {
    printf("%lu %u\n", fib(22), ack(2, 6));
    hanoi(8, 'A', 'B', 'C');
    printf("\n%d movimientos\n", movs);
    return 0;
}
