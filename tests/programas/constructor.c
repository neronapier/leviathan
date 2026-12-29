#include <stdio.h>
#include <stdlib.h>
static int listo;
__attribute__((constructor)) static void antes(void) { listo = 41; }
static void despues(void) { printf("adios %d\n", listo); }
int main(void) { atexit(despues); listo++; printf("listo %d\n", listo); return 0; }
