// SA over gates g on m vars with an EXACT fixed point Pr_p[g=-1]=p, p=K/2^L,
// maximizing tower value  max_leaf (H0 + d/(r-1))/I0 , where (biased spectrum at mu=1-2p):
//   r = a/(1-mu^2), d = H_mu(g) + a*(log2(1-mu^2) - h0/(1-mu^2)), h0=-mu^2 log2 mu^2.
// Moves: same-level swaps (exact) and level-pair moves (K cells at level w vs 2^L-K at w+1).
// usage: biasa m K L iters T0 T1 seed leaffile(lines "H0 I0")
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t rs; static inline uint64_t rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double urand(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int m,N,K,L; double p,mu,s2,h0; double *w,*Bpow0,*Bpow1; int*g; double*c,*nc; int nleaf; double LH[4096],LI[4096];
static inline double B(int S,int x){int k=__builtin_popcount(S&x),j=__builtin_popcount(S)-k; return w[x]*Bpow0[j]*Bpow1[k];}
double ent(double v){double q=v*v; return q>0?-q*log2(q):0;}
double value(double*cc,double*Hout,double*aout,double*Dout){
  double H=0,a=0; for(int S=0;S<N;S++){H+=ent(cc[S]); a+=__builtin_popcount(S)*cc[S]*cc[S];}
  double r=a/s2; double d=H+a*(log2(s2)-h0/s2); *Hout=H;*aout=a;
  if(r<=1.0+1e-9) {*Dout=-1e9; return -1e9;}
  double D=d/(r-1); *Dout=D; double best=-1e9;
  for(int i=0;i<nleaf;i++){double v=(LH[i]+D)/LI[i]; if(v>best)best=v;} return best;
}
int main(int argc,char**argv){
  m=atoi(argv[1]);K=atoi(argv[2]);L=atoi(argv[3]); long iters=atol(argv[4]); double T0=atof(argv[5]),T1=atof(argv[6]); rs=atol(argv[7])*0x9E3779B97F4A7C15ULL+7;
  FILE*F=fopen(argv[8],"r"); nleaf=0; while(fscanf(F,"%lf %lf",&LH[nleaf],&LI[nleaf])==2)nleaf++; fclose(F);
  N=1<<m; p=(double)K/(1<<L); mu=1-2*p; s2=1-mu*mu; h0=(mu!=0)?-mu*mu*log2(mu*mu):0;
  w=malloc(N*sizeof(double)); for(int x=0;x<N;x++){int k=__builtin_popcount(x); w[x]=pow(p,k)*pow(1-p,m-k);}
  double sg=sqrt(s2); Bpow0=malloc((m+1)*sizeof(double));Bpow1=malloc((m+1)*sizeof(double));
  for(int j=0;j<=m;j++){Bpow0[j]=pow((1-mu)/sg,j); Bpow1[j]=pow((-1-mu)/sg,j);}
  g=malloc(N*sizeof(int)); c=malloc(N*sizeof(double)); nc=malloc(N*sizeof(double));
  // init: dictator profile, random arrangement within levels
  int *lev[32]; int cnt[32]={0}; for(int k=0;k<=m;k++) lev[k]=malloc(N*sizeof(int));
  for(int x=0;x<N;x++){int k=__builtin_popcount(x); lev[k][cnt[k]++]=x;}
  for(int x=0;x<N;x++) g[x]=(x&1)?-1:1;
  for(int k=0;k<=m;k++){ // shuffle values within level
    int*vals=malloc(cnt[k]*sizeof(int)); for(int i=0;i<cnt[k];i++)vals[i]=g[lev[k][i]];
    for(int i=cnt[k]-1;i>0;i--){int j=rnd()%(i+1);int t=vals[i];vals[i]=vals[j];vals[j]=t;}
    for(int i=0;i<cnt[k];i++)g[lev[k][i]]=vals[i]; free(vals);}
  for(int S=0;S<N;S++){double s=0;for(int x=0;x<N;x++)s+=g[x]*B(S,x);c[S]=s;}
  double H,a,D; double cur=value(c,&H,&a,&D); double best=cur; int*bg=malloc(N*sizeof(int)); memcpy(bg,g,N*sizeof(int)); double bD=D,bH=H,ba=a;
  int A1=K, A2=(1<<L)-K; int fl[64]; int nf;
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    nf=0;
    if(urand()<0.85){ // same-level swap
      int k=1+rnd()%(m-1); int x=lev[k][rnd()%cnt[k]], y=lev[k][rnd()%cnt[k]]; if(g[x]==g[y]) continue; fl[nf++]=x; fl[nf++]=y;
    } else { // level pair move: A1 cells at level k flip one way, A2 at level k+1 the other way
      int k=rnd()%m; int dir=(rnd()&1)?1:-1; // dir=1: level k cells -1->+1 , level k+1 cells +1->-1
      int ok=1;
      for(int i=0;i<A1&&ok;i++){int tries=0,x; do{x=lev[k][rnd()%cnt[k]];tries++;}while((g[x]!=-dir||0)&&tries<200);
        for(int j=0;j<nf;j++) if(fl[j]==x) ok=0; if(g[x]!=-dir) ok=0; fl[nf++]=x;}
      for(int i=0;i<A2&&ok;i++){int tries=0,x; do{x=lev[k+1][rnd()%cnt[k+1]];tries++;}while(g[x]!=dir&&tries<200);
        for(int j=0;j<nf;j++) if(fl[j]==x) ok=0; if(g[x]!=dir) ok=0; fl[nf++]=x;}
      if(!ok) continue;
    }
    for(int S=0;S<N;S++){double v=c[S]; for(int j=0;j<nf;j++){int x=fl[j]; v-=2*g[x]*B(S,x);} nc[S]=v;}
    double H2,a2,D2; double v=value(nc,&H2,&a2,&D2);
    if(v>=cur||urand()<exp((v-cur)/T)){ for(int j=0;j<nf;j++) g[fl[j]]=-g[fl[j]]; double*t=c;c=nc;nc=t; cur=v;
      if(cur>best+1e-12){best=cur;memcpy(bg,g,N*sizeof(int));bD=D2;bH=H2;ba=a2;} }
  }
  // exact check of fixed point with integers (long double ok for m<=12 small L)
  long double P=0; for(int x=0;x<N;x++) if(bg[x]==-1) P+=(long double)w[x];
  printf("m=%d p=%d/%d best value=%.12f D=%.12f Hmu=%.12f a=%.12f Pr[-1]=%.15Lf\n",m,K,1<<L,best,bD,bH,ba,P);
  int nh=(N+3)/4; for(int k=nh-1;k>=0;k--){int v=0;for(int j=0;j<4;j++){int x=4*k+j; if(x<N&&bg[x]==-1)v|=1<<j;} printf("%x",v);} printf("\n");
  return 0;
}
