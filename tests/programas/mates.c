#include <math.h>
#include <stdio.h>
static double integral(double (*f)(double), double a, double b, int n) {
    double h = (b - a) / n, s = 0.5 * (f(a) + f(b));
    for (int i = 1; i < n; i++) s += f(a + i * h);
    return s * h;
}
static double cuad(double x) { return x * x; }
static float media(const float *v, int n) { float s = 0; for (int i = 0; i < n; i++) s += v[i]; return s / (float)n; }
int main(void) {
    static const float v[] = {1.5f, 2.25f, -3.0f, 8.125f, 0.0f};
    printf("%.6f %.6f\n", integral(sin, 0, 3.14159265358979, 1000), integral(cuad, 0, 3, 600));
    printf("%.6f %.6f %.4f\n", sqrt(2.0), pow(1.1, 10), media(v, 5));
    printf("%d %d\n", (int)floor(-2.5), (int)(7.99));
    return 0;
}
