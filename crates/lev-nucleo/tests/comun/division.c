// Valores que al azar no salen nunca: el mínimo entre -1, y el último elemento de una tabla.
#define N __attribute__((noinline,used))
typedef long long ll;
int g1; ll g2; double gd;
N int divide(int a,int b){return a/b+a%b;}
N int cociente(int a,int b){return a/b;}
N int resto(int a,int b){return a%b;}
N ll divide8(ll a,ll b){return a/b+a%b;}
N double fundida(double a,double b,double c){return __builtin_fma(a,b,c);}
void _start(void){g1=divide(g1,7)+cociente(g1,g1)+resto(g1,9);g2=divide8(g2,11);gd=fundida(gd,gd,2);for(;;);}
