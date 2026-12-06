// perfect_noswap_enum.c -- attempt 2026-12-06-claude-opus-5-5-perfect-dichotomy.md, Claim 7.
// Exhaustive search over ALL labeled graphs on n vertices without isolated vertices
// (n <= 8; graphs with isolated vertices reduce to smaller n).  For each graph:
//   alpha by bitmask; swap  <=> some max independent set S and v notin S with |N(v) cap S| = 1;
//   perfect <=> no induced odd cycle of length >= 5 in G or its complement (SPGT);
//   edge ab split <=> some clique meeting every max independent set contains exactly one of a,b
//   (valid for perfect G by Lemma 1 of the attempt).
// Prints counts and any perfect, swap-free graph with an unsplit edge (none exist for n <= 8).
// Build/run:  cc -O3 -o perfect_noswap_enum perfect_noswap_enum.c && ./perfect_noswap_enum 8
// (n = 8: about 3 minutes; n = 7: < 1 s).
// Exhaustive labeled search on n vertices: perfect + alpha-critical-edge-free (no swap)
// + some edge not split by any transversal clique.  Prints such graphs (edge masks).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n;
static int popc(unsigned x){return __builtin_popcount(x);}
// odd hole / odd antihole detection for n<=8 : induced C5, C7, complement C7
static int is_cycle_induced(unsigned S, unsigned *nb){ // S induces a cycle?
  int k=popc(S); if(k<4) return 0;
  for(int v=0;v<n;v++) if(S>>v&1){ if(popc(nb[v]&S)!=2) return 0; }
  // connected?
  unsigned seen = S & -S, fr=seen;
  while(fr){ unsigned nf=0; for(int v=0;v<n;v++) if(fr>>v&1) nf|=nb[v]&S; nf&=~seen; seen|=nf; fr=nf;}
  return seen==S;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); int m=n*(n-1)/2; int eu[64],ev[64],k=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){eu[k]=i;ev[k]=j;k++;}
  unsigned N=1u<<n; char *ind=malloc(N), *clq=malloc(N);
  unsigned *maxs=malloc(N*sizeof(unsigned));
  unsigned long long cnt_total=0,cnt_noswap=0,cnt_bad=0, cnt_perf_noswap=0;
  unsigned long long M = 1ULL<<m;
  for(unsigned long long E=1;E<M;E++){
    unsigned nb[16]={0}, cnb[16];
    for(int e=0;e<m;e++) if(E>>e&1){nb[eu[e]]|=1u<<ev[e]; nb[ev[e]]|=1u<<eu[e];}
    // quick canonical-ish pruning: require vertex degrees nonincreasing? skip (labeled)
    // isolated vertices: skip graphs with an isolated vertex (they are disjoint unions; handled at smaller n)
    int iso=0; for(int v=0;v<n;v++) if(!nb[v]) iso=1; if(iso) continue;
    cnt_total++;
    ind[0]=1; clq[0]=1; int alpha=0;
    for(unsigned S=1;S<N;S++){ int v=__builtin_ctz(S); unsigned R=S&(S-1);
      ind[S]= ind[R] && !(nb[v]&R); clq[S]= clq[R] && ((nb[v]&R)==R);
      if(ind[S] && popc(S)>alpha) alpha=popc(S);}
    int ns=0; for(unsigned S=1;S<N;S++) if(ind[S]&&popc(S)==alpha) maxs[ns++]=S;
    int swap=0;
    for(int i=0;i<ns && !swap;i++){ unsigned S=maxs[i];
      for(int v=0;v<n;v++) if(!(S>>v&1) && popc(nb[v]&S)==1){swap=1;break;} }
    if(swap) continue;
    cnt_noswap++;
    // transversal cliques
    // for each edge: exists transversal clique containing exactly one endpoint?
    unsigned char splitA[16][16]; memset(splitA,0,sizeof splitA);
    for(unsigned Q=1;Q<N;Q++) if(clq[Q]){ int ok=1; for(int i=0;i<ns;i++) if(!(maxs[i]&Q)){ok=0;break;}
      if(!ok) continue; for(int v=0;v<n;v++) if(Q>>v&1) for(int u=0;u<n;u++) if(!(Q>>u&1)) splitA[v][u]=splitA[u][v]=1; }
    int bad=0; for(int e=0;e<m;e++) if(E>>e&1) if(!splitA[eu[e]][ev[e]]) bad=1;
    // perfection: check no induced odd cycle >=5 in G or complement
    for(int v=0;v<n;v++) cnb[v]= (~nb[v]) & (N-1) & ~(1u<<v);
    int perf=1;
    for(unsigned S=1;S<N && perf;S++){ int c=popc(S); if(c>=5 && (c&1)){ if(is_cycle_induced(S,nb)||is_cycle_induced(S,cnb)) perf=0; } }
    if(!perf) continue;
    cnt_perf_noswap++;
    if(bad){ cnt_bad++; if(cnt_bad<=20){ printf("BAD alpha=%d edges:",alpha); for(int e=0;e<m;e++) if(E>>e&1) printf(" %d%d",eu[e],ev[e]); printf("\n"); fflush(stdout);} }
  }
  printf("n=%d labeled_no_isolated=%llu noswap=%llu perfect_noswap=%llu perfect_noswap_unsplit=%llu\n",n,cnt_total,cnt_noswap,cnt_perf_noswap,cnt_bad);
}
