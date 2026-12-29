// Una función local con más argumentos que registros: LLVM la llama sin reservar la zona que el convenio guarda para los
// ocho primeros, y los demás quedan donde esa zona estaría.
#define N __attribute__((noinline,used))
typedef long long ll;
static __attribute__((noinline)) ll diez(ll a,ll b,ll c,ll d,ll e,ll f,ll g,ll h,ll i,ll j){return (a-b)*3+(c^d)-(e|f)+(g&h)*5+i*7-j;}
N ll una(ll a,ll b,ll c){return diez(a,b,c,a+1,b+2,c+3,a^b,b^c,a*c,b-a)+1;}
N ll otra(ll*p){return diez(p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7],p[8],p[9])-p[1];}
void _start(void){ll v[10];for(int k=0;k<10;k++)((volatile ll*)v)[k]=k+1;v[0]=una(1,2,3)+otra(v);*(volatile ll*)v=v[0];for(;;);}
