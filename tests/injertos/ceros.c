// `bsr` y `bsf` no definen el resultado si el origen es 0, y quien los usa da por hecho que no lo es.
#include <stdint.h>
#include <stdio.h>
#define F __attribute__((noinline, noclone))
F unsigned alto(uint32_t v) { return 31 - __builtin_clz(v); }
F unsigned ceros(uint32_t v) { return __builtin_clz(v); }
F unsigned bajo(uint64_t v) { return __builtin_ctzll(v) >> 3; }
F unsigned registro(unsigned tope, uint64_t n, unsigned max) {
    unsigned a = alto((uint32_t)(n - 1)) - 2, b = alto((uint32_t)n) + 1, c = alto(max) + 2, m = b < c ? b : c, t = tope ? tope : 11;
    if (a < t) t = a;
    if (m > t) t = m;
    return t < 5 ? 5 : t > 12 ? 12 : t;
}
int main(void) { for (uint64_t k = 2; k < 1u << 31; k = k * 3 + 1) printf("%u %u %u %u %u\n", alto(k), ceros(k), bajo(k << 5), registro(0, k, 200), registro(9, k, k)); return 0; }
