/* Datos con nombres que salen en el preludio: los dos primeros solo en sus comentarios o como parte de otra palabra;
   el tercero es un tipo suyo. */
int registros = 1, rot = 2, par64 = 3;
__attribute__((noinline)) int anotar(int x) { registros += x; rot ^= x; par64 -= x; return registros; }
int main(int n, char **v) { return anotar(n); }
