// Datos a los que se llega por la tabla de direcciones: nadie la cambia, y ningún puntero cae en ella.
#define N __attribute__((noinline,used))
int total=3; int cuenta[4]={1,2,3,4};
N void anota(int*p,int v){*p=v;total=v+1;}
N int guarda(int*p,int v){*p=v;return total;}
N int cambia(short*p,int k){p[1]=k;cuenta[k&3]+=k;return total;}
void _start(void){int x;anota(&x,2);x+=guarda(&x,3)+cambia((short*)&x,5);for(;;);}
