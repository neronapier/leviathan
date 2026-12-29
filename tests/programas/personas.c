#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { const char *nombre; int edad; float nota; } Persona;
static Persona ps[] = {{"Gonzales Alberto", 31, 7.5f}, {"Perez Juan", 24, 9.25f}, {"Lopez Marta", 45, 6.0f}, {"Diaz Elena", 24, 8.0f}};
static int por_edad(const void *a, const void *b) {
    const Persona *x = a, *y = b;
    return x->edad != y->edad ? x->edad - y->edad : strcmp(x->nombre, y->nombre);
}
static int por_nota(const void *a, const void *b) {
    float x = ((const Persona *)a)->nota, y = ((const Persona *)b)->nota;
    return (x < y) - (x > y);
}
static void ver(const char *t) {
    printf("%s\n", t);
    for (size_t i = 0; i < 4; i++) printf("  %-18s %d %.2f\n", ps[i].nombre, ps[i].edad, ps[i].nota);
}
int main(void) {
    qsort(ps, 4, sizeof *ps, por_edad); ver("Por edad");
    qsort(ps, 4, sizeof *ps, por_nota); ver("Por nota");
    return 0;
}
