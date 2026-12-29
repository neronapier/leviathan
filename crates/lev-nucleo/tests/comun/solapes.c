// Bucles que copian entre dos punteros: el orden de lecturas y escrituras solo se nota si se solapan.
typedef unsigned long ul; typedef unsigned char uc;
#define N __attribute__((noinline,used))
N void copia(char*d,const char*s,ul n){
#pragma clang loop unroll_count(16)
while(n--)*d++=*s++;}
N void copia8(char*d,const char*s,ul n){
#pragma clang loop unroll_count(8)
for(ul i=0;i<n;i++)d[i]=s[i];}
N void copia4(int*d,const int*s,ul n){
#pragma clang loop unroll_count(8)
for(ul i=0;i<n;i++)d[i]=s[i];}
N void suma1(uc*d,const uc*s,ul n){
#pragma clang loop unroll_count(8)
for(ul i=0;i<n;i++)d[i]=s[i]+1;}
N void mezcla(int*d,const int*a,const int*b,ul n){
#pragma clang loop unroll_count(4)
for(ul i=0;i<n;i++)d[i]=a[i]^b[i];}
N void atras(char*d,const char*s,ul n){
#pragma clang loop unroll_count(8)
while(n){n--;d[n]=s[n];}}
N void fija(char*d,const char*s){for(int i=0;i<24;i++)d[i]=s[i];}
#define C1(i) d[i]=s[i];
#define C4(i) C1(i)C1(i+1)C1(i+2)C1(i+3)
#define C16 C4(0)C4(4)C4(8)C4(12)
// Un camino con muchos accesos antes que otro: las propuestas del primero no pueden dejar fuera las del segundo.
N void bloques(char*d,const char*s,ul n){do{C16 d+=16;s+=16;}while(--n);}
N void dos(char*d,const char*s,int m){if(m>7){C16}else{for(int i=0;i<16;i++)d[i]^=1;C16}}
N void tres(char*d,const char*s,int m){if(m==3){C16}else if(m>40){C4(0)C4(4)d[20]=m;}else{C4(4)C4(12)C4(0)}}
N int cuatro(int*d,const int*s,int m,int k){int r=0;if(m>5){C16 r=1;}if(k>9){d+=16;C16 r+=2;}if(m+k==4){d+=3;C4(0)C4(4)r=9;}return r;}
// Las llama a todas y tira lo que dejen: sin verlo, un `void` que acaba con su puntero en el registro de retorno no se
// distingue de una función que lo devuelve.
static char x[256],y[256];static int v[64],w[64];
void _start(void){copia(x,y,99);copia8(x,y,99);copia4(v,w,9);suma1((uc*)x,(uc*)y,99);mezcla(v,w,w+9,9);atras(x,y,99);fija(x,y);bloques(x,y,3);dos(x,y,3);tres(x,y,3);v[0]=cuatro(v,w,3,4);for(;;);}
