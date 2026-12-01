/* Search over F2-additive codes C = {u -> (sym_1(u),...,sym_n(u)) : u in F2^m},
 * sym_i(u) = (<u,h_i>, <u,k_i>) in F2^2 = {0,1,2,3}. Uniform distribution on C (2^m words).
 * pi = Pr[4 iid codewords separated] = Pr_{b,c,d}[exists i: sym_i(b),sym_i(c),sym_i(d) are the 3 nonzero symbols]
 * (translate so the first codeword is 0). Objective R = log2(1/(1-pi))/(3n).
 * Hill climbing / annealing over columns (pairs (h,k) linearly independent).
 * Usage: addsearch m n iters seed  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
static int m,n,K,NB; static uint64_t rs; static inline uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int H[64],Kc[64];
static uint64_t *Set; /* Set[(i*4+s)*NB + ...] bitset of w with sym_i(w)=s */
static int sym(int i,int u){return (__builtin_parity(u&H[i]))|(__builtin_parity(u&Kc[i])<<1);}
static void build(int i){for(int s=0;s<4;s++)memset(Set+(i*4+s)*NB,0,8*NB);
  for(int w=0;w<K;w++){int s=sym(i,w);Set[(i*4+s)*NB+w/64]|=1ULL<<(w%64);}}
static double pival(void){
  long long good=0; uint64_t acc[64];
  for(int u=0;u<K;u++)for(int v=0;v<K;v++){
    memset(acc,0,8*NB); int any=0;
    for(int i=0;i<n;i++){int a=sym(i,u),b=sym(i,v); if(a&&b&&a!=b){int t=a^b; uint64_t*S=Set+(i*4+t)*NB; for(int j=0;j<NB;j++)acc[j]|=S[j]; any=1;}}
    if(any)for(int j=0;j<NB;j++)good+=__builtin_popcountll(acc[j]);}
  return (double)good/((double)K*K*K);}
static void randcol(int i){do{H[i]=rnd()%K;Kc[i]=rnd()%K;}while(H[i]==0||Kc[i]==0||H[i]==Kc[i]);}
int main(int argc,char**argv){m=atoi(argv[1]);n=atoi(argv[2]);long iters=atol(argv[3]);rs=atoll(argv[4])*0x9E3779B97F4A7C15ULL+7;
  K=1<<m;NB=(K+63)/64;Set=malloc(8*(size_t)NB*4*n);
  for(int i=0;i<n;i++){randcol(i);build(i);}
  double cur=pival(),best=cur; int bH[64],bK[64]; memcpy(bH,H,sizeof H);memcpy(bK,Kc,sizeof Kc);
  double T0=0.01;
  for(long it=0;it<iters;it++){
    double T=T0*(1-(double)it/iters);
    int i=rnd()%n; int oh=H[i],ok=Kc[i];
    randcol(i);build(i);double nv=pival();
    if(nv>=cur||exp((nv-cur)/T)>(rnd()%1000000)/1e6){cur=nv; if(cur>best+1e-15){best=cur;memcpy(bH,H,sizeof H);memcpy(bK,Kc,sizeof Kc);}}
    else{H[i]=oh;Kc[i]=ok;build(i);}
  }
  printf("m=%d n=%d best pi=%.12f R=%.12f cols:",m,n,best,log2(1/(1-best))/(3*n));
  for(int i=0;i<n;i++)printf(" %d,%d",bH[i],bK[i]);printf("\n");return 0;}
