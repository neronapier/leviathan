#include <stdio.h>
#include <string.h>
static char mapa[7][12] = {"#########.", "#E..#...#.", "##.##.#.#.", "#.....#.#.", "#.###.#.#.", "#...#.#S#.", "#########."};
static int cola[80][3], ini, fin;
static void meter(int y, int x, int d) { if (mapa[y][x] == '#' || mapa[y][x] == '+') return; if (mapa[y][x] == 'S') { printf("salida en %d pasos\n", d); return; } mapa[y][x] = '+'; cola[fin][0] = y; cola[fin][1] = x; cola[fin++][2] = d; }
int main(void) {
    meter(1, 1, 0);
    while (ini < fin) {
        int y = cola[ini][0], x = cola[ini][1], d = cola[ini][2] + 1; ini++;
        meter(y + 1, x, d); meter(y - 1, x, d); meter(y, x + 1, d); meter(y, x - 1, d);
    }
    for (int i = 0; i < 7; i++) puts(mapa[i]);
    printf("%d celdas\n", fin);
    return 0;
}
