#include <stdint.h>
#include <stdio.h>
static uint64_t semilla = 0x9e3779b97f4a7c15u;
static uint64_t azar(void) { semilla ^= semilla << 13; semilla ^= semilla >> 7; semilla ^= semilla << 17; return semilla; }
static int unos(uint64_t x) { int n = 0; while (x) { x &= x - 1; n++; } return n; }
static uint32_t voltear(uint32_t x) { uint32_t r = 0; for (int i = 0; i < 32; i++) r = r << 1 | (x >> i & 1); return r; }
int main(void) {
    int h[8] = {0};
    for (int i = 0; i < 1000; i++) h[azar() >> 61]++;
    for (int i = 0; i < 8; i++) printf("%d ", h[i]);
    uint64_t x = azar();
    printf("\n%016llx %d %08x\n", (unsigned long long)x, unos(x), voltear(0x12345678));
    printf("%d %d %u\n", -17 / 4, -17 % 4, 4000000000u / 7);
    return 0;
}
