/* Incremental min-conflicts tabu search for G-invariant trifferent codes.
 * Usage: orbit_tabu2 n seed maxiters target_words tenure timelimit_s [initfile|-] gen1 [gen2 ...]
 * Generators as in orbit_search.c ("neg", "tr", "cyc", "cycA-B", "P:.../S:...",
 * and "T:v" = translation by the base-3 word v (string of n digits, coord 0 first)).
 * conf[o] = number of unordered pairs {x,y} of current code words (both != rep(o))
 *           such that {rep(o),x,y} has no rainbow coordinate.  Since the code is
 *           G-invariant, sum_{o in code} |o|*conf[o] = 3 * (#bad triples).
 * Output (stdout): the code as base-3 integers (digit i = coordinate i) when cost 0.
 * The output must be checked independently (check_trifferent.py); the search is
 * only a heuristic.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int n,N; static uint64_t rs;
static inline uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
typedef struct { uint32_t m0,m1,m2; } W; static W *wm; static int pw3[21]; static uint32_t FULL;
static inline uint32_t eqm(int a,int b){ W x=wm[a],y=wm[b]; return (x.m0&y.m0)|(x.m1&y.m1)|(x.m2&y.m2); }
static inline int bad3(int a,int b,int c){ return ((eqm(a,b)|eqm(b,c)|eqm(a,c))&FULL)==FULL; }
static int ngen; static int gperm[32][21]; static int gsym[32][21][3];
static void parse_gen(const char *s){
  int g=ngen++;
  for(int i=0;i<n;i++){ gperm[g][i]=i; for(int a=0;a<3;a++) gsym[g][i][a]=a; }
  if(!strcmp(s,"cyc")){ for(int i=0;i<n;i++) gperm[g][i]=(i+1)%n; return; }
  if(!strcmp(s,"tr")){ for(int i=0;i<n;i++) for(int a=0;a<3;a++) gsym[g][i][a]=(a+1)%3; return; }
  if(!strcmp(s,"neg")){ for(int i=0;i<n;i++) for(int a=0;a<3;a++) gsym[g][i][a]=(3-a)%3; return; }
  if(!strncmp(s,"T:",2)){ for(int i=0;i<n;i++) for(int a=0;a<3;a++) gsym[g][i][a]=(a+s[2+i]-'0')%3; return; }
  if(!strncmp(s,"cyc",3)){ int A=0,B; if(strchr(s,'-')) sscanf(s+3,"%d-%d",&A,&B); else sscanf(s+3,"%d",&B);
    for(int i=A;i<B;i++) gperm[g][i]=(i+1<B)?i+1:A; return; }
  const char *p=s;
  if(*p=='P'){ p+=2; for(int i=0;i<n;i++){ gperm[g][i]=strtol(p,(char**)&p,10); if(*p==',')p++; } }
  if(*p=='/') p++;
  if(*p=='S'){ p+=2; for(int i=0;i<n;i++){ for(int a=0;a<3;a++) gsym[g][i][a]=p[a]-'0'; p+=3; if(*p==',')p++; } }
}
static int apply(int g,int x){ int y=0; for(int i=0;i<n;i++){ int a=(x/pw3[i])%3; y+=gsym[g][i][a]*pw3[gperm[g][i]]; } return y; }
static int *orbof,norb,*ostart,*olist,*osize,*rep;
static int *good,ngood,*gid; static int *code,M; static char *inS; static int *inorb;
static long *conf;
/* add (delta=+1) or remove (delta=-1) word v, updating conf; v must not be in code when adding */
static void upd_word(int v,int delta){
  for(int i=0;i<ngood;i++){ int r=rep[good[i]]; if(r==v) continue; uint32_t erv=eqm(r,v); if(erv==FULL){ /* r==v impossible */ }
    long c=0; for(int k=0;k<M;k++){ int x=code[k]; if(x==r||x==v) continue; if(((erv|eqm(r,x)|eqm(v,x))&FULL)==FULL) c++; }
    conf[i]+=delta*c; }
}
static void add_orbit(int o){ inorb[o]=1; for(int k=0;k<osize[o];k++){ int v=olist[ostart[o]+k]; upd_word(v,1); code[M++]=v; inS[v]=1; } }
static void rem_orbit(int o){ inorb[o]=0; for(int k=0;k<osize[o];k++){ int v=olist[ostart[o]+k];
    for(int j=0;j<M;j++) if(code[j]==v){ code[j]=code[--M]; break; } inS[v]=0; upd_word(v,-1); } }
int main(int argc,char**argv){
  n=atoi(argv[1]); rs=strtoull(argv[2],0,10)*2654435761ULL+12345; long iters=atol(argv[3]); int target=atoi(argv[4]); int tenure=atoi(argv[5]); int tlim=atoi(argv[6]); const char*initf=argv[7];
  pw3[0]=1; for(int i=1;i<=n;i++) pw3[i]=pw3[i-1]*3; N=pw3[n]; FULL=(1u<<n)-1;
  for(int a=8;a<argc;a++) parse_gen(argv[a]);
  wm=malloc(sizeof(W)*N);
  for(int x=0;x<N;x++){ W w={0,0,0}; for(int i=0;i<n;i++){ int a=(x/pw3[i])%3; if(a==0)w.m0|=1u<<i; else if(a==1)w.m1|=1u<<i; else w.m2|=1u<<i; } wm[x]=w; }
  orbof=malloc(sizeof(int)*N); for(int x=0;x<N;x++) orbof[x]=-1;
  olist=malloc(sizeof(int)*N); ostart=malloc(sizeof(int)*(N+1)); osize=malloc(sizeof(int)*(N+1)); rep=malloc(sizeof(int)*(N+1));
  int pos=0,*stack=malloc(sizeof(int)*N); norb=0;
  for(int x=0;x<N;x++) if(orbof[x]<0){ int sp=0; stack[sp++]=x; orbof[x]=norb; ostart[norb]=pos; rep[norb]=x;
    while(sp){ int y=stack[--sp]; olist[pos++]=y; for(int g=0;g<ngen;g++){ int z=apply(g,y); if(orbof[z]<0){ orbof[z]=norb; stack[sp++]=z; } } }
    osize[norb]=pos-ostart[norb]; norb++; }
  /* orbits that are internally trifferent */
  good=malloc(sizeof(int)*norb); gid=malloc(sizeof(int)*norb); ngood=0;
  for(int o=0;o<norb;o++){ int r=rep[o],ok=1; int s=osize[o];
    for(int a=0;a<s&&ok;a++) for(int b=a+1;b<s&&ok;b++){ int x=olist[ostart[o]+a],y=olist[ostart[o]+b]; if(x==r||y==r) continue; if(bad3(r,x,y)) ok=0; }
    gid[o]=-1; if(ok){ gid[o]=ngood; good[ngood++]=o; } }
  fprintf(stderr,"n=%d gens=%d orbits=%d good=%d\n",n,ngen,norb,ngood);
  code=malloc(sizeof(int)*(target+4096)); inS=calloc(N,1); inorb=calloc(norb,sizeof(int)); conf=calloc(ngood,sizeof(long)); M=0;
  long *tabu=calloc(ngood,sizeof(long));
  if(initf && strcmp(initf,"-")){ FILE*f=fopen(initf,"r"); char b[64];
    while(fscanf(f,"%63s",b)==1){ if(b[0]=='#'){ char c; while((c=fgetc(f))!='\n'&&c!=EOF); continue; } int w=0; for(int i=0;i<n;i++) w+=(b[i]-'0')*pw3[i]; int o=orbof[w]; if(!inorb[o]&&gid[o]>=0) add_orbit(o); } fclose(f);
    fprintf(stderr,"init %d words\n",M); }
  while(M<target){ int o=good[rnd()%ngood]; if(!inorb[o]) add_orbit(o); }
  long best=1L<<60; time_t t0=time(0); static int cl[1<<22];
  for(long it=0;it<iters;it++){
    if((it&63)==0 && time(0)-t0>tlim){ fprintf(stderr,"TIMEOUT best %ld\n",best); break; }
    long cost=0; for(int i=0;i<ngood;i++) if(inorb[good[i]]) cost+=conf[i]*osize[good[i]];
    if(cost<best){ best=cost; fprintf(stderr,"it %ld size %d cost %ld t=%lds\n",it,M,cost/3,(long)(time(0)-t0)); }
    if(cost==0){ printf("# n=%d size=%d\n",n,M); for(int k=0;k<M;k++){ int w=code[k]; for(int i=0;i<n;i++) putchar('0'+(w/pw3[i])%3); putchar('\n'); } fflush(stdout); return 0; }
    int nc=0,worst=-1;
    if(rnd()%2){ for(int i=0;i<ngood;i++) if(inorb[good[i]]&&conf[i]>0&&tabu[i]<=it) cl[nc++]=i; if(nc) worst=cl[rnd()%nc]; }
    if(worst<0){ long mx=-1; nc=0; for(int i=0;i<ngood;i++){ if(!inorb[good[i]]||tabu[i]>it) continue; if(conf[i]>mx){mx=conf[i];nc=0;} if(conf[i]==mx) cl[nc++]=i; }
      if(nc) worst=cl[rnd()%nc]; else { for(int i=0;i<ngood;i++) if(inorb[good[i]]) cl[nc++]=i; worst=cl[rnd()%nc]; } }
    rem_orbit(good[worst]); tabu[worst]=it+tenure+rnd()%(tenure+1);
    while(M<target){
      long bv=1L<<60; nc=0;
      for(int i=0;i<ngood;i++){ if(inorb[good[i]]) continue; long c=conf[i]; if(tabu[i]>it && c>0) continue;
        if(c<bv){bv=c;nc=0;} if(c==bv) cl[nc++]=i; }
      int bi=cl[rnd()%nc]; add_orbit(good[bi]); tabu[bi]=it+tenure/2;
    }
  }
  fprintf(stderr,"FAIL best %ld\n",best/3); return 1;
}
