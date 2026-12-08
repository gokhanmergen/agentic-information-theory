/* Independent cross-check of mn_search.c.
   Enumerates first codebooks A ⊆ {0,1}^n up to the full hyperoctahedral group (coordinate
   permutations and coordinate flips, applied simultaneously to both codes, preserve unique
   decodability) by orderly generation: A, written as an increasing list, is kept only if it
   is lexicographically minimal among all its images.  This property is inherited by the
   prefix obtained by deleting the largest element, so non-canonical nodes may be pruned.
   For each A the largest partner is alpha(G_A) where b ~ b' iff b' - b in (A - A)\{0};
   alpha is computed by plain exhaustive branching (no colouring bound).
   Pruning: by the role swap (A,B) -> (B,A) we may assume |A| <= |B|; then a node A whose
   extensions could reach a product >= T needs alpha(G_A) >= |A| and alpha(G_A)^2 >= T.
   Output: for every k the maximum of alpha(G_A) over visited canonical A with |A| = k
   (exact profile f(k) for all k with f(k) >= max(k, ceil(sqrt T))), and the max product. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, N, T, G;
static int perm[4000][32];
static int A[40];
static int prof[40];
static long long nodes;
static int adjm[32][32];
static int best_prod = 0;
static int bestA[40], bestk;
static void build_group(void){
  int p[8]; for (int i=0;i<n;i++) p[i]=i;
  G = 0;
  /* iterate permutations via Heap-free simple recursion over all n! orders */
  int idx[8]; int total=1; for(int i=2;i<=n;i++) total*=i;
  for (int t=0;t<total;t++){
    /* decode t as factorial number to a permutation */
    int avail[8]; for(int i=0;i<n;i++) avail[i]=i; int r=t; int cnt=n;
    for (int i=0;i<n;i++){ int f=1; for(int j=2;j<=cnt-1;j++) f*=j; int q=r/f; r%=f; idx[i]=avail[q]; for(int j=q;j<cnt-1;j++) avail[j]=avail[j+1]; cnt--; }
    for (int fl=0; fl<N; fl++){
      for (int x=0;x<N;x++){ int y=0; for(int i=0;i<n;i++) if(x>>i&1) y|=1<<idx[i]; perm[G][x]=y^fl; }
      G++;
    }
  }
  (void)p;
}
static int cmpint(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int canonical(int k){
  int img[40];
  for (int g=0; g<G; g++){
    for (int i=0;i<k;i++) img[i]=perm[g][A[i]];
    qsort(img,k,sizeof(int),cmpint);
    for (int i=0;i<k;i++){ if (img[i]<A[i]) return 0; if (img[i]>A[i]) break; }
  }
  return 1;
}
/* plain exhaustive MIS */
static int bestmis;
static void mis(int *cand, int nc, int sz){
  if (sz + nc <= bestmis) return;
  if (nc == 0){ if (sz > bestmis) bestmis = sz; return; }
  int v = cand[0];
  int c2[32], n2=0;
  for (int i=1;i<nc;i++) if (!adjm[v][cand[i]]) c2[n2++]=cand[i];
  mis(c2, n2, sz+1);
  mis(cand+1, nc-1, sz);
}
static int alpha(void){
  int cand[32]; for(int i=0;i<N;i++) cand[i]=i; bestmis=0; mis(cand,N,0); return bestmis;
}
static void build_graph(int k){
  memset(adjm,0,sizeof adjm);
  for (int i=0;i<k;i++) for (int j=0;j<k;j++) if (i!=j){
    /* d = A[i]-A[j] in Z^n; b' = b + d must be binary */
    for (int b=0;b<N;b++){
      int ok=1, b2=0;
      for (int c=0;c<n;c++){ int v = (b>>c&1) + (A[i]>>c&1) - (A[j]>>c&1); if (v<0||v>1){ok=0;break;} b2|=v<<c; }
      if (ok){ adjm[b][b2]=adjm[b2][b]=1; }
    }
  }
}
static int sq;
static void dfs(int k){
  /* A[0..k-1] canonical */
  nodes++;
  build_graph(k);
  int al = alpha();
  if (al > prof[k]) prof[k] = al;
  if (k*al > best_prod){ best_prod = k*al; bestk=k; memcpy(bestA,A,sizeof(int)*k); }
  if (al < k+1 || al < sq) return;          /* no extension A_f with |A_f| <= |B|, product >= T */
  for (int x = A[k-1]+1; x < N; x++){
    A[k]=x;
    if (canonical(k+1)) dfs(k+1);
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); T=atoi(argv[2]); N=1<<n; sq=1; while(sq*sq<T) sq++;
  build_group();
  for (int x=0;x<N;x++){ A[0]=x; if (canonical(1)) dfs(1); }
  printf("n=%d T=%d group=%d canonical_nodes=%lld\n", n, T, G, nodes);
  for (int k=1;k<=N;k++) if (prof[k]) printf(" k=%d max_alpha_seen=%d\n", k, prof[k]);
  printf("max product seen=%d with A:", best_prod); for(int i=0;i<bestk;i++) printf(" %d",bestA[i]); printf("\n");
  return 0;
}
