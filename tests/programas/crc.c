#include <stdint.h>
#include <stdio.h>
static uint32_t tabla[256];
static void preparar(void) {
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) c = c & 1 ? 0xedb88320u ^ (c >> 1) : c >> 1;
        tabla[i] = c;
    }
}
static uint32_t crc(const char *s) {
    uint32_t c = ~0u;
    while (*s) c = tabla[(c ^ (unsigned char)*s++) & 255] ^ (c >> 8);
    return ~c;
}
int main(void) {
    preparar();
    printf("%08x\n%08x\n%08x\n", crc("123456789"), crc(""), crc("Leviathan"));
    return 0;
}
