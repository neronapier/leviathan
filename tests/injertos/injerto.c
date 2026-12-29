/* Se enlaza con cada programa de prueba. Si LEV_INJ dice un archivo, lo pone en BASE y desvía cada función de LEV_INJ_F
   (original:nueva, en hexadecimal) a la suya. LEV_INJ_C recibe cuántas veces se entró. Sin variables no hace nada. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#define BASE 0x20000000ul
#define PASOS 0x1f000000ul
#define CUENTA 0x1e000000ul
__attribute__((constructor(101))) static void injerta(void)
{
    const char *a = getenv("LEV_INJ"), *l = getenv("LEV_INJ_F"), *c = getenv("LEV_INJ_C");
    if (!a || !l || !c) return;
    int f = open(a, O_RDONLY), g = open(c, O_RDWR);
    struct stat s;
    if (f < 0 || g < 0 || fstat(f, &s)) _exit(97);
    if (mmap((void *)BASE, s.st_size, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_FIXED_NOREPLACE | MAP_PRIVATE, f, 0) == MAP_FAILED) _exit(97);
    if (mmap((void *)CUENTA, 4096, PROT_READ | PROT_WRITE, MAP_FIXED_NOREPLACE | MAP_SHARED, g, 0) == MAP_FAILED) _exit(97);
    uint8_t *p = mmap((void *)PASOS, 1 << 20, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_FIXED_NOREPLACE | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) _exit(97);
    close(f), close(g);
    while (*l) {
        char *q;
        uint64_t de = strtoull(l, &q, 16), a = strtoull(q + 1, &q, 16);
        l = *q ? q + 1 : q;
        uint8_t *t = p;
        /* lock inc [CUENTA]; jmp a */
#ifdef __i386__
        enum { N = 8 };
        memcpy(p, "\xf0\xff\x05\x00\x00\x00\x1e\xe9", N);
#else
        enum { N = 10 };
        memcpy(p, "\xf0\x48\xff\x04\x25\x00\x00\x00\x1e\xe9", N);
#endif
        int32_t r = (int32_t)(a - (uintptr_t)(p + N + 4));
        memcpy(p + N, &r, 4);
        p += 16;
        uintptr_t pag = de & ~4095ul;
        if (mprotect((void *)pag, 8192, PROT_READ | PROT_WRITE | PROT_EXEC) && mprotect((void *)pag, 4096, PROT_READ | PROT_WRITE | PROT_EXEC)) _exit(97);
        r = (int32_t)((uintptr_t)t - (de + 5));
        *(uint8_t *)(uintptr_t)de = 0xe9;
        memcpy((void *)(uintptr_t)(de + 1), &r, 4);
    }
    unsetenv("LEV_INJ"), unsetenv("LEV_INJ_F"), unsetenv("LEV_INJ_C");
}
