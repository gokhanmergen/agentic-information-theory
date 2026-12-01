// Exhaustive search over all Boolean functions f:{0,1}^n -> {+-1}, n<=5, with f(0)=+1
// (output negation symmetry). Gray-code enumeration with incremental Walsh coefficients.
// Reports max H/I over all non-constant f, and max H/(I-1) over balanced f with I>1.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
int main(int argc,char**argv){
  int n=atoi(argv[1]); int N=1<<n;
  static double phi[65]; for(int c=0;c<=N;c++){double p=(double)c*c/((double)N*N); phi[c]=p>0?-p*log2(p):0;}
  int8_t chi[32][32]; for(int x=0;x<N;x++)for(int S=0;S<N;S++) chi[x][S]=(__builtin_popcount(x&S)&1)?-1:1;
  int f[32]; for(int x=0;x<N;x++) f[x]=1;
  int c[32]; for(int S=0;S<N;S++) c[S]=0; c[0]=N; // all +1
  long E=0; // # undirected disagreeing edges
  double bestR=-1,bestB=-1; uint64_t bestRf=0,bestBf=0; double bRH=0,bRI=0,bBH=0,bBI=0;
  long cntR=0,cntB=0; static double bestH[65][200]; static uint64_t bestF[65][200]; for(int i=0;i<65;i++)for(int j=0;j<200;j++)bestH[i][j]=-1;
  uint64_t total=1ULL<<(N-1);
  uint64_t code=0; // bits of truth table for x=1..N-1 : bit (x-1)
  for(uint64_t k=1;k<total;k++){
    int b=__builtin_ctzll(k); int x=b+1; // flip f[x]
    int d=0; for(int i=0;i<n;i++) d+= (f[x]!=f[x^(1<<i)]);
    E += n-2*d;
    int fo=f[x]; for(int S=0;S<N;S++) c[S]-=2*fo*chi[x][S];
    f[x]=-fo; code^=(1ULL<<x);
    double H=0; for(int S=0;S<N;S++) H+=phi[abs(c[S])];
    double I=2.0*E/N;
    if(H>bestH[c[0]+32][E]){bestH[c[0]+32][E]=H;bestF[c[0]+32][E]=code;}
    double r=H/I;
    if(r>bestR+1e-12){bestR=r;bestRf=code;bRH=H;bRI=I;cntR=1;} else if(fabs(r-bestR)<=1e-12) cntR++;
    if(c[0]==0 && I>1.0+1e-12){ double rb=H/(I-1); if(rb>bestB+1e-12){bestB=rb;bestBf=code;bBH=H;bBI=I;cntB=1;} else if(fabs(rb-bestB)<=1e-12) cntB++; }
  }
  // code bit x set => f(x)=-1
  printf("n=%d maxH/I=%.15f H=%.15f I=%.6f count=%ld table(bit x => f(x)=-1)=0x%llx\n",n,bestR,bRH,bRI,cntR,(unsigned long long)bestRf);
  printf("n=%d balanced max H/(I-1)=%.15f H=%.15f I=%.6f count=%ld table=0x%llx\n",n,bestB,bBH,bBI,cntB,(unsigned long long)bestBf);
  for(int i=0;i<65;i++)for(int j=0;j<200;j++) if(bestH[i][j]>=0) printf("LEAF n=%d c0=%d E=%d H=%.15f I=%.10f table=0x%llx\n",n,i-32,j,bestH[i][j],2.0*j/N,(unsigned long long)bestF[i][j]);
  return 0;
}
