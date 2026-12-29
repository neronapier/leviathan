/* La mitad de C de Caja.cs. */
#define NI __attribute__((noinline, noclone))
static int total;
static NI int limitar(int x) { return x > 1000 ? 1000 : x; }
int cobrar(int importe) { total += limitar(importe); return total; }
int caja_abrir(void) { total = 0; return 1; }
