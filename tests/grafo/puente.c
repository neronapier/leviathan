/* La mitad de C. Sin jni.h: solo hacen falta las formas. La tabla de RegisterNatives es { nombre, firma, función }. */
#include <stdint.h>
typedef const void *const *Entorno;
typedef struct { const char *nombre, *firma; void *funcion; } Metodo;
#define NI __attribute__((noinline, noclone))

static NI int limitar(int x) { return x > 1000 ? 1000 : x; }
int32_t Java_es_prueba_Puente_sumar(Entorno *e, void *clase, int32_t a, int32_t b) { return limitar(a + b); }
void *Java_es_prueba_Puente_saludo(Entorno *e, void *yo, void *nombre) {
    return ((void *(*)(Entorno *, const char *))(*e)[167])(e, "hola desde C");
}
static int64_t cuadrado(Entorno *e, void *clase, int64_t x) { return x * x + 1; }
static const Metodo metodos[] = { { "registrada", "(J)J", (void *)cuadrado } };
int32_t JNI_OnLoad(Entorno *vm, void *r) {
    Entorno *e = 0;
    if (((int (*)(Entorno *, void **, int))(*vm)[6])(vm, (void **)&e, 0x10006)) return -1;
    void *c = ((void *(*)(Entorno *, const char *))(*e)[6])(e, "es/prueba/Puente");
    ((int (*)(Entorno *, void *, const Metodo *, int))(*e)[215])(e, c, metodos, 1);
    return 0x10006;
}
