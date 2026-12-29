#include <stdio.h>
static double a[3][3] = {{2, 1, -1}, {-3, -1, 2}, {-2, 1, 2}};
static double b[3] = {8, -11, -3};
static double det(double m[3][3]) {
    return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}
int main(void) {
    printf("det %.3f\n", det(a));
    for (int i = 0; i < 3; i++) {
        double p = a[i][i];
        for (int j = 0; j < 3; j++) a[i][j] /= p;
        b[i] /= p;
        for (int k = 0; k < 3; k++) if (k != i) {
            double f = a[k][i];
            for (int j = 0; j < 3; j++) a[k][j] -= f * a[i][j];
            b[k] -= f * b[i];
        }
    }
    printf("x=%.4f y=%.4f z=%.4f\n", b[0], b[1], b[2]);
    return 0;
}
