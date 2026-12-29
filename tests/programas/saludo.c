#include <stdio.h>
int main(int argc, char **argv) {
    printf("argumentos: %d\n", argc);
    for (int i = 1; i < argc; i++) printf("%d: %s\n", i, argv[i]);
    puts("fin");
    return argc + 2;
}
