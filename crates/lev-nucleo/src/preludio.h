/* Tipos y ayudas del código recuperado por Leviathan.
   Compilar con: -std=gnu17 -fwrapv -fno-strict-aliasing */
#ifndef LEVIATHAN_PRELUDIO
#define LEVIATHAN_PRELUDIO
#include <stdbool.h>
#include <stdint.h>

/* Resultado devuelto en dos registros. */
typedef struct { uint64_t a, b; } par64;
#if __SIZEOF_POINTER__ == 4
/* Con registros de 32 bits, los dos son las mitades de un entero de 64: una estructura se devolvería en memoria. */
static inline par64 en_par(uint64_t x)
{
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    return (par64){x >> 32, (uint32_t)x};
#else
    return (par64){(uint32_t)x, x >> 32};
#endif
}
#endif
/* Lo mismo en dos registros de coma flotante. */
typedef struct { double a, b; } par_doble;
/* Valor del puntero de pila al entrar en la función: en x86, la llamada ha dejado ahí la dirección de retorno. */
#if defined(__x86_64__)
#define pila_al_entrar ((uint64_t)__builtin_dwarf_cfa() - 8)
#elif defined(__i386__)
#define pila_al_entrar ((uint64_t)(uintptr_t)__builtin_dwarf_cfa() - 4)
#else
#define pila_al_entrar ((uint64_t)(uintptr_t)__builtin_dwarf_cfa())
#endif
/* Función de la que no se conoce la firma. */
typedef uint64_t funcion();

static inline uint64_t double_bits(double x) { uint64_t r; __builtin_memcpy(&r, &x, 8); return r; }
static inline double bits_double(uint64_t x) { double r; __builtin_memcpy(&r, &x, 8); return r; }
static inline uint32_t float_bits(float x) { uint32_t r; __builtin_memcpy(&r, &x, 4); return r; }
static inline float bits_float(uint32_t x) { float r; __builtin_memcpy(&r, &x, 4); return r; }

static inline uint8_t popcount8(uint8_t x) { return (uint8_t)__builtin_popcountll(x); }
static inline uint8_t clz8(uint8_t x) { return x ? (uint8_t)(__builtin_clzll(x) - 56) : 8; }
static inline uint8_t ctz8(uint8_t x) { return x ? (uint8_t)__builtin_ctzll(x) : 8; }
static inline uint8_t bswap8(uint8_t x) { return x; }
static inline uint8_t rotl8(uint8_t x, uint64_t n) { n &= 7; return n ? (uint8_t)((uint8_t)(x << n) | (x >> (8 - n))) : x; }
static inline int8_t truncar8(double x) { return x >= -128.0 && x < 128.0 ? (int8_t)x : INT8_MIN; }
static inline int8_t redondear8(double x) { return truncar8(__builtin_rint(x)); }
static inline uint8_t mul_alta_u8(uint8_t a, uint8_t b) { return (uint8_t)(((uint16_t)a * b) >> 8); }
static inline int8_t mul_alta_i8(int8_t a, int8_t b) { return (int8_t)(((int16_t)a * b) >> 8); }
static inline uint8_t division_larga_u8(uint8_t hi, uint8_t lo, uint8_t b) { return (uint8_t)(((uint16_t)hi << 8 | lo) / b); }
static inline uint8_t resto_larga_u8(uint8_t hi, uint8_t lo, uint8_t b) { return (uint8_t)(((uint16_t)hi << 8 | lo) % b); }
static inline int8_t division_larga_i8(int8_t hi, uint8_t lo, int8_t b) { return (int8_t)((int16_t)((uint16_t)hi << 8 | lo) / b); }
static inline int8_t resto_larga_i8(int8_t hi, uint8_t lo, int8_t b) { return (int8_t)((int16_t)((uint16_t)hi << 8 | lo) % b); }

static inline uint16_t popcount16(uint16_t x) { return (uint16_t)__builtin_popcountll(x); }
static inline uint16_t clz16(uint16_t x) { return x ? (uint16_t)(__builtin_clzll(x) - 48) : 16; }
static inline uint16_t ctz16(uint16_t x) { return x ? (uint16_t)__builtin_ctzll(x) : 16; }
static inline uint16_t bswap16(uint16_t x) { return __builtin_bswap16(x); }
static inline uint16_t rotl16(uint16_t x, uint64_t n) { n &= 15; return n ? (uint16_t)((uint16_t)(x << n) | (x >> (16 - n))) : x; }
static inline int16_t truncar16(double x) { return x >= -32768.0 && x < 32768.0 ? (int16_t)x : INT16_MIN; }
static inline int16_t redondear16(double x) { return truncar16(__builtin_rint(x)); }
static inline uint16_t mul_alta_u16(uint16_t a, uint16_t b) { return (uint16_t)(((uint32_t)a * b) >> 16); }
static inline int16_t mul_alta_i16(int16_t a, int16_t b) { return (int16_t)(((int32_t)a * b) >> 16); }
static inline uint16_t division_larga_u16(uint16_t hi, uint16_t lo, uint16_t b) { return (uint16_t)(((uint32_t)hi << 16 | lo) / b); }
static inline uint16_t resto_larga_u16(uint16_t hi, uint16_t lo, uint16_t b) { return (uint16_t)(((uint32_t)hi << 16 | lo) % b); }
static inline int16_t division_larga_i16(int16_t hi, uint16_t lo, int16_t b) { return (int16_t)((int32_t)((uint32_t)hi << 16 | lo) / b); }
static inline int16_t resto_larga_i16(int16_t hi, uint16_t lo, int16_t b) { return (int16_t)((int32_t)((uint32_t)hi << 16 | lo) % b); }

static inline uint32_t popcount32(uint32_t x) { return (uint32_t)__builtin_popcountll(x); }
static inline uint32_t clz32(uint32_t x) { return x ? (uint32_t)(__builtin_clzll(x) - 32) : 32; }
static inline uint32_t ctz32(uint32_t x) { return x ? (uint32_t)__builtin_ctzll(x) : 32; }
static inline uint32_t bswap32(uint32_t x) { return __builtin_bswap32(x); }
static inline uint32_t rotl32(uint32_t x, uint64_t n) { n &= 31; return n ? (uint32_t)((uint32_t)(x << n) | (x >> (32 - n))) : x; }
static inline int32_t truncar32(double x) { return x >= -2147483648.0 && x < 2147483648.0 ? (int32_t)x : INT32_MIN; }
static inline int32_t redondear32(double x) { return truncar32(__builtin_rint(x)); }
static inline uint32_t mul_alta_u32(uint32_t a, uint32_t b) { return (uint32_t)(((uint64_t)a * b) >> 32); }
static inline int32_t mul_alta_i32(int32_t a, int32_t b) { return (int32_t)(((int64_t)a * b) >> 32); }
#if __SIZEOF_POINTER__ == 4
/* Aquí dividir 64 bits es llamar a la biblioteca, y puede que la función recuperada sea esa. */
static inline uint32_t resto_larga_u32(uint32_t hi, uint32_t lo, uint32_t b) { hi %= b; for (int bit_n = 31; bit_n >= 0; bit_n--) { uint32_t sale = hi >> 31; hi = hi << 1 | (lo >> bit_n & 1); if (sale || hi >= b) hi -= b; } return hi; }
static inline uint32_t division_larga_u32(uint32_t hi, uint32_t lo, uint32_t b) { uint32_t cociente = 0; hi %= b; for (int bit_n = 31; bit_n >= 0; bit_n--) { uint32_t sale = hi >> 31; hi = hi << 1 | (lo >> bit_n & 1); cociente <<= 1; if (sale || hi >= b) { hi -= b; cociente |= 1; } } return cociente; }
#else
static inline uint32_t division_larga_u32(uint32_t hi, uint32_t lo, uint32_t b) { return (uint32_t)(((uint64_t)hi << 32 | lo) / b); }
static inline uint32_t resto_larga_u32(uint32_t hi, uint32_t lo, uint32_t b) { return (uint32_t)(((uint64_t)hi << 32 | lo) % b); }
#endif
static inline int32_t division_larga_i32(int32_t hi, uint32_t lo, int32_t b) { return (int32_t)((int64_t)((uint64_t)hi << 32 | lo) / b); }
static inline int32_t resto_larga_i32(int32_t hi, uint32_t lo, int32_t b) { return (int32_t)((int64_t)((uint64_t)hi << 32 | lo) % b); }

static inline uint64_t popcount64(uint64_t x) { return (uint64_t)__builtin_popcountll(x); }
static inline uint64_t clz64(uint64_t x) { return x ? (uint64_t)(__builtin_clzll(x) - 0) : 64; }
static inline uint64_t ctz64(uint64_t x) { return x ? (uint64_t)__builtin_ctzll(x) : 64; }
static inline uint64_t bswap64(uint64_t x) { return __builtin_bswap64(x); }
static inline uint64_t rotl64(uint64_t x, uint64_t n) { n &= 63; return n ? (uint64_t)((uint64_t)(x << n) | (x >> (64 - n))) : x; }
static inline int64_t truncar64(double x) { return x >= -9223372036854775808.0 && x < 9223372036854775808.0 ? (int64_t)x : INT64_MIN; }
static inline int64_t redondear64(double x) { return truncar64(__builtin_rint(x)); }
#ifdef __SIZEOF_INT128__
static inline uint64_t mul_alta_u64(uint64_t a, uint64_t b) { return (uint64_t)(((unsigned __int128)a * b) >> 64); }
static inline int64_t mul_alta_i64(int64_t a, int64_t b) { return (int64_t)(((__int128)a * b) >> 64); }
static inline uint64_t division_larga_u64(uint64_t hi, uint64_t lo, uint64_t b) { return (uint64_t)(((unsigned __int128)hi << 64 | lo) / b); }
static inline uint64_t resto_larga_u64(uint64_t hi, uint64_t lo, uint64_t b) { return (uint64_t)(((unsigned __int128)hi << 64 | lo) % b); }
static inline int64_t division_larga_i64(int64_t hi, uint64_t lo, int64_t b) { return (int64_t)((__int128)((unsigned __int128)hi << 64 | lo) / b); }
static inline int64_t resto_larga_i64(int64_t hi, uint64_t lo, int64_t b) { return (int64_t)((__int128)((unsigned __int128)hi << 64 | lo) % b); }
#else
/* Con procesadores de 32 bits el compilador no tiene enteros de 128. */
static inline uint64_t mul_alta_u64(uint64_t a, uint64_t b)
{
    uint64_t x = (a & UINT32_MAX) * (b & UINT32_MAX), y = (a >> 32) * (b & UINT32_MAX) + (x >> 32), z = (a & UINT32_MAX) * (b >> 32) + (y & UINT32_MAX);
    return (a >> 32) * (b >> 32) + (y >> 32) + (z >> 32);
}
static inline int64_t mul_alta_i64(int64_t a, int64_t b) { return (int64_t)(mul_alta_u64((uint64_t)a, (uint64_t)b) - (a < 0 ? (uint64_t)b : 0) - (b < 0 ? (uint64_t)a : 0)); }
static inline uint64_t division_larga_u64(uint64_t hi, uint64_t lo, uint64_t b)
{
    uint64_t q = 0;
    for (int k = 0; k < 64; k++) { uint64_t s = hi >> 63; hi = hi << 1 | lo >> 63; lo <<= 1; q <<= 1; if (s || hi >= b) { hi -= b; q |= 1; } }
    return q;
}
static inline uint64_t resto_larga_u64(uint64_t hi, uint64_t lo, uint64_t b) { return lo - division_larga_u64(hi, lo, b) * b; }
static inline int64_t division_larga_i64(int64_t hi, uint64_t lo, int64_t b)
{
    uint64_t h = hi < 0 ? ~(uint64_t)hi + (lo == 0) : (uint64_t)hi, q = division_larga_u64(h, hi < 0 ? 0 - lo : lo, b < 0 ? 0 - (uint64_t)b : (uint64_t)b);
    return (int64_t)((hi < 0) != (b < 0) ? 0 - q : q);
}
static inline int64_t resto_larga_i64(int64_t hi, uint64_t lo, int64_t b) { return (int64_t)(lo - (uint64_t)division_larga_i64(hi, lo, b) * (uint64_t)b); }
#endif

/* Como MINSD y MAXSD: si un operando no es un número, el resultado es el segundo. */
#define fp_min(a, b) ({ __auto_type a_ = (a); __auto_type b_ = (b); a_ < b_ ? a_ : b_; })
#define fp_max(a, b) ({ __auto_type a_ = (a); __auto_type b_ = (b); a_ > b_ ? a_ : b_; })
#define isunordered(a, b) __builtin_isunordered(a, b)
#define sqrt(x) __builtin_sqrt(x)
#define sqrtf(x) __builtin_sqrtf(x)

#define fma(a, b, c) __builtin_fma(a, b, c)
#define fmaf(a, b, c) __builtin_fmaf(a, b, c)
#define floor(x) __builtin_floor(x)
#define floorf(x) __builtin_floorf(x)
#define ceil(x) __builtin_ceil(x)
#define ceilf(x) __builtin_ceilf(x)
#define trunc(x) __builtin_trunc(x)
#define truncf(x) __builtin_truncf(x)
#define round(x) __builtin_round(x)
#define roundf(x) __builtin_roundf(x)
#define roundeven(x) __builtin_roundeven(x)
#define roundevenf(x) __builtin_roundevenf(x)

#if defined(__x86_64__) || defined(__i386__)
/* Valores de 80 bits del coprocesador x87, por partes: significando, y signo con exponente. */
typedef union { long double x; struct { uint64_t m; uint16_t se; } p; } partes80;
static inline long double real80(uint64_t m, uint16_t se) { partes80 r; r.x = 0; r.p.m = m; r.p.se = se; return r.x; }
static inline uint64_t real80_m(long double x) { partes80 r; r.x = x; return r.p.m; }
static inline uint16_t real80_se(long double x) { partes80 r; r.x = x; return r.p.se; }
/* a * 2^trunc(b), como FSCALE. */
static inline long double escala80(long double a, long double b) { long double r; __asm__("fscale" : "=t"(r) : "0"(a), "u"(b)); return r; }
/* Fuera de rango, el procesador entrega el entero más negativo. */
static inline int16_t real80_a_int16(long double x) { return x >= -32768.0L && x < 32768.0L ? (int16_t)x : INT16_MIN; }
static inline int real80_a_int32(long double x) { return x >= -2147483648.0L && x < 2147483648.0L ? (int)x : INT32_MIN; }
static inline int64_t real80_a_int64(long double x) { return x >= -9223372036854775808.0L && x < 9223372036854775808.0L ? (int64_t)x : INT64_MIN; }
#define sqrtl(x) __builtin_sqrtl(x)
#define fmodl(x, y) __builtin_fmodl(x, y)
#define floorl(x) __builtin_floorl(x)
#define ceill(x) __builtin_ceill(x)
#define truncl(x) __builtin_truncl(x)
#define roundevenl(x) __builtin_roundevenl(x)
#endif

/* FCSR, FPSCR; en AArch64, FPCR y FPSR. */
#if defined(__riscv_flen)
static inline uint32_t leer_estado_fp(void) { unsigned long r; __asm__ volatile("frcsr %0" : "=r"(r)); return (uint32_t)r; }
static inline void fijar_estado_fp(uint32_t x) { __asm__ volatile("fscsr %0" : : "r"((unsigned long)x)); }
#elif defined(__arm__) && defined(__ARM_FP)
static inline uint32_t leer_estado_fp(void) { uint32_t r; __asm__ volatile("vmrs %0, fpscr" : "=r"(r)); return r; }
static inline void fijar_estado_fp(uint32_t x) { __asm__ volatile("vmsr fpscr, %0" : : "r"(x)); }
#elif defined(__aarch64__)
static inline uint32_t leer_estado_fp(void) { uint64_t c, s; __asm__ volatile("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(c), "=r"(s)); return (uint32_t)((c & 0x07ff9f00) | (s & 0xf800009f)); }
static inline void fijar_estado_fp(uint32_t x) { __asm__ volatile("msr fpcr, %0\n\tmsr fpsr, %1" : : "r"((uint64_t)(x & 0x07ff9f00)), "r"((uint64_t)(x & 0xf800009f))); }
#elif defined(__powerpc__) && !defined(_SOFT_FLOAT)
static inline uint32_t leer_estado_fp(void) { double r; __asm__ volatile("mffs %0" : "=d"(r)); return (uint32_t)double_bits(r); }
static inline void fijar_estado_fp(uint32_t x) { __asm__ volatile("mtfsf 255, %0" : : "d"(bits_double(x))); }
#elif defined(__mips_hard_float)
static inline uint32_t leer_estado_fp(void) { uint32_t r; __asm__ volatile("cfc1 %0, $31" : "=r"(r)); return r; }
static inline void fijar_estado_fp(uint32_t x) { __asm__ volatile("ctc1 %0, $31" : : "r"(x)); }
#else
static _Thread_local uint32_t estado_fp_simulado;
static inline uint32_t leer_estado_fp(void) { return estado_fp_simulado; }
static inline void fijar_estado_fp(uint32_t x) { estado_fp_simulado = x; }
#endif

/* Funciones que devuelven varios valores, como las de Go: E enteros y F de coma flotante. */
#define VARIOS(E, F) typedef struct { uint64_t e[E]; double f[F]; } varios_##E##_##F;
#define VARIOS_F(E) VARIOS(E, 0) VARIOS(E, 1) VARIOS(E, 2) VARIOS(E, 3) VARIOS(E, 4) VARIOS(E, 5) VARIOS(E, 6) VARIOS(E, 7) VARIOS(E, 8) \
    VARIOS(E, 9) VARIOS(E, 10) VARIOS(E, 11) VARIOS(E, 12) VARIOS(E, 13) VARIOS(E, 14) VARIOS(E, 15) VARIOS(E, 16)
VARIOS_F(0) VARIOS_F(1) VARIOS_F(2) VARIOS_F(3) VARIOS_F(4) VARIOS_F(5) VARIOS_F(6) VARIOS_F(7) VARIOS_F(8)
VARIOS_F(9) VARIOS_F(10) VARIOS_F(11) VARIOS_F(12) VARIOS_F(13) VARIOS_F(14) VARIOS_F(15) VARIOS_F(16)

#endif
