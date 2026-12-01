// Simulated annealing over balanced Boolean functions on n variables maximizing H/(I-1)
// (O'Donnell-Tan amplified ratio). Move: swap one +1 point with one -1 point.
// usage: sa n iters T0 T1 seed [init_hexfile]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
static uint64_t rs; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double urand(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int n,N; int *f,*c,*nc; double *phi;
static inline int pc(int x){return __builtin_popcount(x);}
double Hof(int*cc){double H=0;for(int S=0;S<N;S++)H+=phi[abs(cc[S])];return H;}
long edges(){long E=0;for(int x=0;x<N;x++)for(int i=0;i<n;i++){int y=x^(1<<i); if(y>x&&f[x]!=f[y])E++;}return E;}
void wht(){for(int S=0;S<N;S++){c[S]=f[S];} for(int h=1;h<N;h<<=1)for(int i=0;i<N;i+=2*h)for(int j=i;j<i+h;j++){int a=c[j],b=c[j+h];c[j]=a+b;c[j+h]=a-b;}}
int main(int argc,char**argv){
  n=atoi(argv[1]);N=1<<n; long iters=atol(argv[2]); double T0=atof(argv[3]),T1=atof(argv[4]); rs=atol(argv[5])*2654435761ULL+12345;
  f=malloc(N*sizeof(int));c=malloc(N*sizeof(int));nc=malloc(N*sizeof(int));phi=malloc((N+1)*sizeof(double));
  for(int k=0;k<=N;k++){double p=(double)k*k/((double)N*N);phi[k]=p>0?-p*log2(p):0;}
  if(argc>6){FILE*F=fopen(argv[6],"r");char buf[1<<16];fscanf(F,"%s",buf);fclose(F); // bit x set => f(x)=-1; hex big-endian string
    int L=strlen(buf); for(int x=0;x<N;x++){int nib=x>>2; char ch=buf[L-1-nib]; int v=(ch<='9')?ch-'0':(ch|32)-'a'+10; f[x]=((v>>(x&3))&1)?-1:1;}}
  else { // random balanced
    for(int x=0;x<N;x++)f[x]=(x<N/2)?1:-1; for(int x=N-1;x>0;x--){int y=rnd()%(x+1);int t=f[x];f[x]=f[y];f[y]=t;} }
  wht(); if(c[0]!=0){fprintf(stderr,"not balanced\n");return 1;}
  long E=edges(); double H=Hof(c); double I=2.0*E/N;
  #define OBJ(H,I) ((I)>1.0? (H)/((I)-1.0) : -1e9+ (I))
  double cur=OBJ(H,I),best=cur; int*bf=malloc(N*sizeof(int)); memcpy(bf,f,N*sizeof(int)); double bH=H,bI=I;
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int a,b; do{a=rnd()%N;}while(f[a]!=1); do{b=rnd()%N;}while(f[b]!=-1);
    // delta edges: flip a then b
    int da=0; for(int i=0;i<n;i++) da+=(f[a]!=f[a^(1<<i)]); long E2=E+n-2*da; f[a]=-1;
    int db=0; for(int i=0;i<n;i++) db+=(f[b]!=f[b^(1<<i)]); E2+=n-2*db; f[b]=1;
    // coefficients: c_S += -2*chi_S(a) + 2*chi_S(b)
    double H2=0; for(int S=0;S<N;S++){int v=c[S]-2*((pc(a&S)&1)?-1:1)+2*((pc(b&S)&1)?-1:1); nc[S]=v; H2+=phi[abs(v)];}
    double I2=2.0*E2/N; double o2=OBJ(H2,I2);
    if(o2>=cur || urand()<exp((o2-cur)/T)){ int*t=c;c=nc;nc=t; E=E2;H=H2;I=I2;cur=o2;
      if(cur>best+1e-12){best=cur;memcpy(bf,f,N*sizeof(int));bH=H;bI=I;} }
    else { f[a]=1; f[b]=-1; }
  }
  printf("n=%d best H/(I-1)=%.12f H=%.12f I=%.10f I*N/2=%ld\n",n,best,bH,bI,(long)llround(bI*N/2));
  // print best table as hex (bit x set => f(x)=-1), big-endian
  int nh=(N+3)/4; for(int k=nh-1;k>=0;k--){int v=0;for(int j=0;j<4;j++){int x=4*k+j; if(x<N&&bf[x]==-1)v|=1<<j;} printf("%x",v);} printf("\n");
  return 0;
}
