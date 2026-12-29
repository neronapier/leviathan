/* Apoyo para el código recuperado de WebAssembly.
 * Compilar con: cc -std=c11 -fwrapv -fno-strict-aliasing -ffp-contract=off -frounding-math ... -lm
 * (gcc 16 sin -frounding-math calcula 0.0 - (double)0 como -0.0). */
#ifndef W_APOYO
#define W_APOYO
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t b[16]; } v128;
/* Referencia: tipo de función y dirección; nula si la dirección es 0. */
typedef struct { uint32_t tipo; void (*f)(void); } ref;
typedef struct { ref *v; uint32_t n; } w_tabla;

#ifndef trampa
#define trampa() abort()
#endif

static uint8_t *memoria;
static uint64_t memoria_tam, w_max_paginas;

/* Acceso a memoria comprobado: M_I32(base, desplazamiento) es una variable de C. */
static inline uint8_t *w_dir(uint64_t base, uint64_t desp, uint64_t n) {
    uint64_t d = base + desp;
    if (d < base || d > memoria_tam || memoria_tam - d < n) trampa();
    return memoria + d;
}
#define W_ACCESO(T) typedef struct __attribute__((packed, may_alias)) { T v; } w_##T;
W_ACCESO(int8_t) W_ACCESO(uint8_t) W_ACCESO(int16_t) W_ACCESO(uint16_t)
W_ACCESO(int32_t) W_ACCESO(uint32_t) W_ACCESO(int64_t) W_ACCESO(float) W_ACCESO(double)
#define W_M(T, p, d) (((w_##T *)w_dir((w_dir_t)(p), d, sizeof(T)))->v)
#define M_I8(p, d) W_M(int8_t, p, d)
#define M_U8(p, d) W_M(uint8_t, p, d)
#define M_I16(p, d) W_M(int16_t, p, d)
#define M_U16(p, d) W_M(uint16_t, p, d)
#define M_I32(p, d) W_M(int32_t, p, d)
#define M_U32(p, d) W_M(uint32_t, p, d)
#define M_I64(p, d) W_M(int64_t, p, d)
#define M_F32(p, d) W_M(float, p, d)
#define M_F64(p, d) W_M(double, p, d)

static inline w_dir_t w_paginas(void) { return (w_dir_t)(memoria_tam >> W_PAGINA); }
static inline w_dir_t w_crece(w_dir_t n) {
    uint64_t a = memoria_tam >> W_PAGINA;
    if (n > w_max_paginas || a + n > w_max_paginas) return (w_dir_t)-1;
    uint8_t *m = realloc(memoria, ((a + n) << W_PAGINA) + 1);
    if (!m) return (w_dir_t)-1;
    memset(m + memoria_tam, 0, (size_t)((uint64_t)n << W_PAGINA));
    memoria = m;
    memoria_tam = (a + n) << W_PAGINA;
    return (w_dir_t)a;
}
static inline void w_copia(w_dir_t d, w_dir_t o, w_dir_t n) {
    uint8_t *a = w_dir(d, 0, n), *b = w_dir(o, 0, n);
    memmove(a, b, n);
}
static inline void w_rellena(w_dir_t d, int32_t v, w_dir_t n) { memset(w_dir(d, 0, n), v & 255, n); }
static inline void w_copia_segmento(const char *s, uint64_t t, uint64_t d, uint32_t o, uint32_t n) {
    uint8_t *a = w_dir(d, 0, n);
    if ((uint64_t)o + n > t) trampa();
    memcpy(a, s + o, n);
}

static inline ref w_ref_(uint32_t t, void (*f)(void)) { ref r = {t, f}; return r; }
#define w_ref(t, f) w_ref_(t, (void (*)(void))f)
static inline ref w_nula(void) { ref r = {0, 0}; return r; }
static inline int32_t w_es_nula(ref r) { return r.f == 0; }
static inline w_tabla w_nueva_tabla(uint32_t n) { w_tabla t = {calloc((size_t)n + 1, sizeof(ref)), n}; return t; }
static inline ref *w_elem(w_tabla *t, uint32_t i) { if (i >= t->n) trampa(); return &t->v[i]; }
/* Función de una tabla, con su firma comprobada. */
static inline void (*w_func(w_tabla *t, uint32_t i, uint32_t tipo))(void) {
    ref r = *w_elem(t, i);
    if (!r.f || r.tipo != tipo) trampa();
    return r.f;
}

static inline int32_t w_div_s32(int32_t a, int32_t b) { if (!b || (a == INT32_MIN && b == -1)) trampa(); return a / b; }
static inline int32_t w_rem_s32(int32_t a, int32_t b) { if (!b) trampa(); return b == -1 ? 0 : a % b; }
static inline uint32_t w_div_u32(uint32_t a, uint32_t b) { if (!b) trampa(); return a / b; }
static inline uint32_t w_rem_u32(uint32_t a, uint32_t b) { if (!b) trampa(); return a % b; }
static inline int64_t w_div_s64(int64_t a, int64_t b) { if (!b || (a == INT64_MIN && b == -1)) trampa(); return a / b; }
static inline int64_t w_rem_s64(int64_t a, int64_t b) { if (!b) trampa(); return b == -1 ? 0 : a % b; }
static inline uint64_t w_div_u64(uint64_t a, uint64_t b) { if (!b) trampa(); return a / b; }
static inline uint64_t w_rem_u64(uint64_t a, uint64_t b) { if (!b) trampa(); return a % b; }

static inline int32_t w_clz32(uint32_t x) { return x ? __builtin_clz(x) : 32; }
static inline int32_t w_ctz32(uint32_t x) { return x ? __builtin_ctz(x) : 32; }
static inline int32_t w_popcnt32(uint32_t x) { return __builtin_popcount(x); }
static inline int32_t w_rotl32(uint32_t x, uint32_t n) { return (int32_t)(x << (n & 31) | x >> (-n & 31)); }
static inline int32_t w_rotr32(uint32_t x, uint32_t n) { return (int32_t)(x >> (n & 31) | x << (-n & 31)); }
static inline int64_t w_clz64(uint64_t x) { return x ? __builtin_clzll(x) : 64; }
static inline int64_t w_ctz64(uint64_t x) { return x ? __builtin_ctzll(x) : 64; }
static inline int64_t w_popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static inline int64_t w_rotl64(uint64_t x, uint64_t n) { return (int64_t)(x << (n & 63) | x >> (-n & 63)); }
static inline int64_t w_rotr64(uint64_t x, uint64_t n) { return (int64_t)(x >> (n & 63) | x << (-n & 63)); }

static inline float w_f32_bits(uint32_t x) { float r; memcpy(&r, &x, 4); return r; }
static inline double w_f64_bits(uint64_t x) { double r; memcpy(&r, &x, 8); return r; }
static inline int32_t w_bits_f32(float x) { int32_t r; memcpy(&r, &x, 4); return r; }
static inline int64_t w_bits_f64(double x) { int64_t r; memcpy(&r, &x, 8); return r; }
/* Mínimo y máximo de wasm: NaN si alguno lo es, y -0 < +0. */
#define W_MINMAX(T, s) \
    static inline T w_min##s(T a, T b) { return a != a || b != b ? a + b : a == b ? (signbit(a) ? a : b) : a < b ? a : b; } \
    static inline T w_max##s(T a, T b) { return a != a || b != b ? a + b : a == b ? (signbit(a) ? b : a) : a > b ? a : b; }
W_MINMAX(float, 32) W_MINMAX(double, 64)

/* Conversión a entero: la normal falla fuera de rango; la saturada recorta. */
#define W_ENTERO(R, T, r, f, bajo, alto, min, max) \
    static inline R w_##r##_de_##f(T x) { if (!(x bajo && x < alto)) trampa(); return (R)x; } \
    static inline R w_##r##_sat_##f(T x) { return x != x ? 0 : !(x bajo) ? min : !(x < alto) ? max : (R)x; }
W_ENTERO(int32_t, float, i32, f32, >= -0x1p31f, 0x1p31f, INT32_MIN, INT32_MAX)
W_ENTERO(int32_t, double, i32, f64, > -2147483649.0, 0x1p31, INT32_MIN, INT32_MAX)
W_ENTERO(int64_t, float, i64, f32, >= -0x1p63f, 0x1p63f, INT64_MIN, INT64_MAX)
W_ENTERO(int64_t, double, i64, f64, >= -0x1p63, 0x1p63, INT64_MIN, INT64_MAX)
W_ENTERO(uint32_t, float, u32, f32, > -1.0f, 0x1p32f, 0, UINT32_MAX)
W_ENTERO(uint32_t, double, u32, f64, > -1.0, 0x1p32, 0, UINT32_MAX)
W_ENTERO(uint64_t, float, u64, f32, > -1.0f, 0x1p64f, 0, UINT64_MAX)
W_ENTERO(uint64_t, double, u64, f64, > -1.0, 0x1p64, 0, UINT64_MAX)
#endif
