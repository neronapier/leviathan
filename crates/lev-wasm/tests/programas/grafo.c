/* Sin biblioteca: clang --target=wasm32 -nostdlib -Wl,--no-entry -Wl,--export=principal */
#define N __attribute__((noinline))
extern void avisa(const char *t, int n);
static int total;
static int cuentas[4] = {1, 2, 3, 4};
typedef int (*op)(int, int);
typedef void (*sola)(void);
N static int suma(int a, int b) { return a + b * 3; }
N static int resta(int a, int b) { return a - b * 5; }
N static void limpia(void) { total = 0; }
static op volatile ops[2] = {suma, resta};
static sola volatile borra = limpia;
N static int recursiva(int n) { return n < 2 ? n : recursiva(n - 1) + recursiva(n - 2); }
N static int aplica(int k, int a) { return ops[k & 1](a, 7); }
N static void anota(int n) { total += n; avisa("anotado", total); }
int principal(int n) {
  borra();
  anota(recursiva(n));
  anota(aplica(n, 4));
  return suma(n, 1) + cuentas[2];
}
