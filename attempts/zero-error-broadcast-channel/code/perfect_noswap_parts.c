// perfect_noswap_parts.c -- attempt 2026-12-06-claude-opus-5-5-perfect-dichotomy.md, Claim 7.
// Exhaustive search over all graphs that contain a fixed partition into k cliques of sizes
// s1..sk (all subsets of cross-part edges).  Every perfect graph with alpha = k has such a
// partition, so running all size profiles of n into k parts covers all perfect graphs on n
// vertices with alpha = k.  Same tests as perfect_noswap_enum.c, restricted to alpha == k.
// Build/run:  cc -O3 -o perfect_noswap_parts perfect_noswap_parts.c && ./perfect_noswap_parts 3 3 3
// The n = 9, k = 3 profiles: 7 1 1 | 6 2 1 | 5 3 1 | 5 2 2 | 4 4 1 | 4 3 2 | 3 3 3 (about 4 min total).
// Enumerate graphs on n<=10 vertices that contain a fixed partition into cliques of given sizes
// (all cross-part edge sets). Keep: alpha == number of parts (so alpha = chibar), no swap,
// some edge not split by a transversal clique (clique meeting every maximum independent set),
// and perfect (no induced odd hole / odd antihole).  Usage: ./parts s1 s2 ... sk
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n;
static int popc(unsigned x){return __builtin_popcount(x);}
static int is_cycle_induced(unsigned S, unsigned *nb){
  for(int v=0;v<n;v++) if(S>>v&1){ if(popc(nb[v]&S)!=2) return 0; }
  unsigned seen = S & -S, fr=seen;
  while(fr){ unsigned nf=0; for(int v=0;v<n;v++) if(fr>>v&1) nf|=nb[v]&S; nf&=~seen; seen|=nf; fr=nf;}
  return seen==S;
}
int main(int argc,char**argv){
  int k=argc-1, part[16]; n=0;
  for(int i=0;i<k;i++){int s=atoi(argv[i+1]); for(int j=0;j<s;j++) part[n++]=i;}
  int eu[64],ev[64],m=0; unsigned base[16]={0};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if(part[i]==part[j]){base[i]|=1u<<j;base[j]|=1u<<i;} else {eu[m]=i;ev[m]=j;m++;} }
  unsigned N=1u<<n; char *ind=malloc(N), *clq=malloc(N); unsigned *maxs=malloc(N*sizeof(unsigned));
  unsigned long long tot=0,good=0,noswap=0,perfns=0,bad=0;
  for(unsigned long long E=0;E<(1ULL<<m);E++){
    unsigned nb[16]; memcpy(nb,base,sizeof nb);
    for(int e=0;e<m;e++) if(E>>e&1){nb[eu[e]]|=1u<<ev[e]; nb[ev[e]]|=1u<<eu[e];}
    tot++;
    ind[0]=1; clq[0]=1; int alpha=0;
    for(unsigned S=1;S<N;S++){ int v=__builtin_ctz(S); unsigned R=S&(S-1);
      ind[S]= ind[R] && !(nb[v]&R); clq[S]= clq[R] && ((nb[v]&R)==R);
      if(ind[S] && popc(S)>alpha) alpha=popc(S);}
    if(alpha!=k) continue; good++;
    int ns=0; for(unsigned S=1;S<N;S++) if(ind[S]&&popc(S)==alpha) maxs[ns++]=S;
    int swap=0;
    for(int i=0;i<ns && !swap;i++){ unsigned S=maxs[i];
      for(int v=0;v<n;v++) if(!(S>>v&1) && popc(nb[v]&S)==1){swap=1;break;} }
    if(swap) continue; noswap++;
    unsigned char sp[16][16]; memset(sp,0,sizeof sp);
    for(unsigned Q=1;Q<N;Q++) if(clq[Q]){ int ok=1; for(int i=0;i<ns;i++) if(!(maxs[i]&Q)){ok=0;break;}
      if(!ok) continue; for(int v=0;v<n;v++) if(Q>>v&1) for(int u=0;u<n;u++) if(!(Q>>u&1)) sp[v][u]=sp[u][v]=1; }
    int isbad=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if((nb[i]>>j&1) && !sp[i][j]) isbad=1;
    unsigned cnb[16]; for(int v=0;v<n;v++) cnb[v]= (~nb[v]) & (N-1) & ~(1u<<v);
    int perf=1;
    for(unsigned S=1;S<N && perf;S++){ int c=popc(S); if(c>=5 && (c&1)){ if(is_cycle_induced(S,nb)||is_cycle_induced(S,cnb)) perf=0; } }
    if(!perf) continue; perfns++;
    if(isbad){ bad++; if(bad<=10){ printf("BAD n=%d alpha=%d edges:",n,alpha); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(nb[i]>>j&1) printf(" %d-%d",i,j); printf("\n"); fflush(stdout);} }
  }
  printf("parts=");for(int i=1;i<argc;i++)printf("%s,",argv[i]);
  printf(" n=%d graphs=%llu alpha_eq_k=%llu noswap=%llu perfect_noswap=%llu perfect_noswap_unsplit=%llu\n",n,tot,good,noswap,perfns,bad);
}
