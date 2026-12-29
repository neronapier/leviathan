typedef unsigned long ul; typedef unsigned u;
#define N __attribute__((noinline))
int g1; static long tabla[8]={3,1,4,1,5,9,2,6}; float gf=1.5f; double gd; char buf[64]; const char *nom="buenos dias";
N int suma(int a,int b){return a+b;}
N u restau(u a,u b){return a-b;}
N long larga(long a,int b){return a*b+g1;}
N float mezclaf(float a,float b,int c){return c>3?a*b:a-b;}
N float fbucle(const float*v,int n){float s=0;for(int i=0;i<n;i++)s+=v[i];return s;}
N double real(double a,float b,long k){return a+b*(double)k;}
N int cmpf(float a,float b){return a<b;}
N int elige(int x){switch(x){case 0:return 7;case 1:return g1;case 2:return suma(x,4);case 3:return 99;case 4:g1=x;return -1;case 5:return 12;case 6:return g1*3;default:return 0;}}
N ul longitud(const char*s){const char*p=s;while(*p)p++;return p-s;}
N void copia(char*d,const char*s,ul n){while(n--)*d++=*s++;}
N int busca(long x){for(int i=0;i<8;i++)if(tabla[i]==x)return i;return -1;}
N u hash(const unsigned char*s,u n){u h=2166136261u;for(u i=0;i<n;i++){h^=s[i];h*=16777619u;}return h;}
N int muchos(int a,int b,int c,int d,int e,int f,int g,int h,int i,long j){return a+b*c-d+e*f-g+h*i+(int)j;}
N double muchosf(double a,double b,double c,double d,double e,double f,double g,double h,double i,float j){return a*b+c*d+e*f+g*h+i*j;}
N int divide(int a,int b){return a/b+a%b;}
N ul dividu(ul a,ul b){return a/b^a%b;}
N int fact(int n){return n<2?1:n*fact(n-1);}
N int llama(int(*f)(int,int),int x){return f(x,x+1);}
N short corto(short a,signed char b){return a*b;}
N int marco(int n){volatile int v[10];for(int i=0;i<10;i++)v[i]=i*n;int s=0;for(int i=0;i<10;i++)s+=v[i];return s;}
void _start(void){g1=suma(1,2)+restau(3,4)+larga(5,6);gf=mezclaf(gf,2,g1)+fbucle(&gf,1);gd=real(gd,gf,3)+muchosf(1,2,3,4,5,6,7,8,9,gf);g1+=cmpf(gf,1)+elige(g1)+longitud(nom)+busca(9)+hash((void*)nom,4)+muchos(1,2,3,4,5,6,7,8,9,10)+divide(g1,7)+dividu(g1,9)+fact(5)+llama(suma,g1)+corto(g1,3)+marco(g1);copia(buf,nom,5);for(;;);}
