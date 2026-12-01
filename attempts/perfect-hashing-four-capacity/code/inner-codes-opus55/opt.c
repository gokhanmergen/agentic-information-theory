/* Maximize pi(P) = Pr[4 iid draws from P on {0,1,2,3}^n are separated in some coordinate].
 * Rate of concatenation with iid random outer code + expurgation: R = log2(1/(1-pi))/(3n).
 * Method: column generation + Baum-Eagon growth transform (monotone for homogeneous
 * polynomials with nonnegative coefficients).
 * Usage: opt n Kmax seeds outer_iters [initfile]
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static int n,NW,NP; static int p5[16],p4[16];
static double *Wp,*g; static int *sup; static double *P; static int K,Kmax;
static uint64_t rs; static double urand(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>11)*(1.0/9007199254740992.0);}
static int dig(int w,int i){return (w>>2*i)&3;}
static int *w2p; /* word index -> pattern index (digits 0..3) */
static void compute_g(void){
  memset(Wp,0,sizeof(double)*NP);
  for(int a=0;a<K;a++)for(int b=0;b<K;b++){double pab=P[a]*P[b]; int x=sup[a],y=sup[b];
    for(int c=0;c<K;c++){int z=sup[c]; int idx=0;
      for(int i=0;i<n;i++){int u=dig(x,i),v=dig(y,i),t=dig(z,i);
        int m=(u!=v&&u!=t&&v!=t)?6-u-v-t:4; idx+=m*p5[i];}
      Wp[idx]+=pab*P[c];}}
  for(int i=0;i<n;i++){ for(int base=0;base<NP;base++){ if((base/p5[i])%5) continue;
      double f[5],s=0; for(int m=0;m<5;m++){f[m]=Wp[base+m*p5[i]];} s=f[0]+f[1]+f[2]+f[3];
      for(int a=0;a<4;a++) Wp[base+a*p5[i]]=f[4]+s-f[a]; }}
  for(int w=0;w<NW;w++) g[w]=1.0-Wp[w2p[w]];
}
static double pival(void){double s=0;for(int a=0;a<K;a++)s+=P[a]*g[sup[a]];return s;}
int main(int argc,char**argv){
  n=atoi(argv[1]);Kmax=atoi(argv[2]);int seeds=atoi(argv[3]);int outer=atoi(argv[4]);
  NW=1<<(2*n);NP=1;for(int i=0;i<n;i++){p5[i]=NP;NP*=5;}
  Wp=malloc(sizeof(double)*NP);g=malloc(sizeof(double)*NW);w2p=malloc(sizeof(int)*NW);
  for(int w=0;w<NW;w++){int s=0;for(int i=0;i<n;i++)s+=dig(w,i)*p5[i];w2p[w]=s;}
  sup=malloc(sizeof(int)*(Kmax+NW));P=malloc(sizeof(double)*(Kmax+NW));
  double gbest=0; int bestK=0; int bsup[4096]; double bP[4096];
  for(int sd=1;sd<=seeds;sd++){
    rs=sd*0x9E3779B97F4A7C15ULL+1;
    K=0;
    if(argc>5){FILE*f=fopen(argv[5],"r");char b[64];double wt;while(fscanf(f,"%63s %lf",b,&wt)==2){int w=0;for(int i=0;i<n;i++)w|=(b[i]-'0')<<2*i;sup[K]=w;P[K]=wt;K++;}fclose(f);
      double s=0;for(int a=0;a<K;a++){P[a]*=1+0.02*(urand()-0.5)*(sd>1);s+=P[a];}for(int a=0;a<K;a++)P[a]/=s;}
    else{int k0=4+(int)(urand()*Kmax/2); if(k0>Kmax)k0=Kmax; if(k0>NW)k0=NW; for(int a=0;a<k0;a++){int w;int dup;do{w=(int)(urand()*NW);dup=0;for(int b=0;b<K;b++)if(sup[b]==w)dup=1;}while(dup);sup[K]=w;P[K]=urand()+0.1;K++;}
      double s=0;for(int a=0;a<K;a++)s+=P[a];for(int a=0;a<K;a++)P[a]/=s;}
    double pi=0;
    for(int it=0;it<outer;it++){
      for(int be=0;be<30;be++){compute_g();pi=pival();for(int a=0;a<K;a++)P[a]*=g[sup[a]]/pi;}
      compute_g();pi=pival();
      /* prune */
      int k2=0;for(int a=0;a<K;a++)if(P[a]>1e-7){sup[k2]=sup[a];P[k2]=P[a];k2++;}K=k2;
      {double s=0;for(int a=0;a<K;a++)s+=P[a];for(int a=0;a<K;a++)P[a]/=s;}
      compute_g();pi=pival();
      /* add best outside word(s) if g>pi */
      if(K<Kmax){ int bw=-1;double bg=pi*(1+1e-9);
        for(int w=0;w<NW;w++){if(g[w]<=bg)continue;int in=0;for(int a=0;a<K;a++)if(sup[a]==w){in=1;break;} if(!in){bg=g[w];bw=w;}}
        if(bw>=0){double e=0.02;for(int a=0;a<K;a++)P[a]*=(1-e);sup[K]=bw;P[K]=e;K++;}
      }
    }
    compute_g();pi=pival(); double mg=0;for(int w=0;w<NW;w++)if(g[w]>mg)mg=g[w];
    double R=log2(1/(1-pi))/(3*n);
    fprintf(stderr,"seed %d K=%d pi=%.10f maxg-pi=%.2e R=%.10f\n",sd,K,pi,mg-pi,R);
    if(pi>gbest){gbest=pi;bestK=K;for(int a=0;a<K;a++){bsup[a]=sup[a];bP[a]=P[a];}}
  }
  printf("# n=%d best pi=%.12f R=%.12f K=%d\n",n,gbest,log2(1/(1-gbest))/(3*n),bestK);
  for(int a=0;a<bestK;a++){for(int i=0;i<n;i++)printf("%d",dig(bsup[a],i));printf(" %.12f\n",bP[a]);}
  return 0;}
