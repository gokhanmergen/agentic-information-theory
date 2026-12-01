/* Exact search: does a 4-hash code of length n and size M exist?
 * Columns = surjections [M]->[4] up to symbol relabeling (set partitions into exactly 4 blocks).
 * DFS: branch on the lowest uncovered 4-subset; prune with (cols left)*(max new coverage) < uncovered.
 * Usage: exact n M */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define W 6
typedef struct{uint64_t b[W];} bs;
static int n,M,NS,NC; static int quad[400][4]; static bs *cov; static int *colv; static int **colsfor; static int *ncolsfor;
static int sol[32]; static long long nodes=0;
static int pc(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->b[i]);return c;}
static int pcand(const bs*a,const bs*u){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->b[i]&u->b[i]);return c;}
static int dfs(int d,bs unc){
  nodes++;
  int u=pc(&unc); if(u==0){return 1;}
  if(d==n) return 0;
  int left=n-d;
  /* bound */
  int mx=0; for(int c=0;c<NC;c++){int v=pcand(&cov[c],&unc); if(v>mx)mx=v;}
  if((long long)mx*left<u) return 0;
  int s=-1; for(int i=0;i<W;i++) if(unc.b[i]){s=i*64+__builtin_ctzll(unc.b[i]);break;}
  for(int t=0;t<ncolsfor[s];t++){int c=colsfor[s][t];
    bs nu; for(int i=0;i<W;i++) nu.b[i]=unc.b[i]&~cov[c].b[i];
    sol[d]=c; if(dfs(d+1,nu)) return 1;}
  return 0;}
int main(int argc,char**argv){n=atoi(argv[1]);M=atoi(argv[2]);
  NS=0; for(int a=0;a<M;a++)for(int b=a+1;b<M;b++)for(int c=b+1;c<M;c++)for(int d=c+1;d<M;d++){quad[NS][0]=a;quad[NS][1]=b;quad[NS][2]=c;quad[NS][3]=d;NS++;}
  /* enumerate restricted growth strings with exactly 4 blocks */
  int cap=200000; cov=calloc(cap,sizeof(bs)); colv=malloc(sizeof(int)*cap*M); NC=0;
  int rg[16]; long long tot=1; for(int i=0;i<M;i++) tot*=4;
  for(long long x=0;x<tot;x++){long long y=x; int mxv=-1,ok=1; for(int i=0;i<M;i++){rg[i]=y%4;y/=4; if(rg[i]>mxv+1){ok=0;break;} if(rg[i]>mxv)mxv=rg[i];}
    if(!ok||mxv!=3) continue;
    bs z; memset(&z,0,sizeof z);
    for(int q=0;q<NS;q++){int a=rg[quad[q][0]],b=rg[quad[q][1]],c=rg[quad[q][2]],d=rg[quad[q][3]];
      if(a!=b&&a!=c&&a!=d&&b!=c&&b!=d&&c!=d) z.b[q/64]|=1ULL<<(q%64);}
    cov[NC]=z; memcpy(colv+NC*M,rg,sizeof(int)*M); NC++;}
  colsfor=malloc(sizeof(int*)*NS); ncolsfor=calloc(NS,sizeof(int));
  for(int q=0;q<NS;q++){colsfor[q]=malloc(sizeof(int)*NC); for(int c=0;c<NC;c++) if(cov[c].b[q/64]>>(q%64)&1) colsfor[q][ncolsfor[q]++]=c;}
  bs all; memset(&all,0,sizeof all); for(int q=0;q<NS;q++) all.b[q/64]|=1ULL<<(q%64);
  fprintf(stderr,"M=%d n=%d quads=%d cols=%d\n",M,n,NS,NC);
  int r=dfs(0,all);
  printf("n=%d M=%d: %s (nodes %lld)\n",n,M,r?"EXISTS":"NONE",nodes);
  if(r){ /* print words */ for(int w=0;w<M;w++){for(int i=0;i<n;i++){ /* column i */ printf("%d",colv[sol[i]*M+w]);} printf("\n");} }
  return 0;}
