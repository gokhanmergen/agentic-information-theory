/* Exhaustive search for M(n) = max |A||B| over uniquely decodable pairs in {0,1}^n, n <= 5.
   Usage: ./mn_search n T   -- decides whether some UD pair has |A||B| >= T.
   Method: UD <=> (A-A) ∩ (B-B) = {0} (differences taken in Z^n).  For fixed A the best B is a
   maximum independent set of the graph G_A on {0,1}^n with b~b' iff b'-b in A-A\{0}.
   WLOG (simultaneous coordinate flips of both codes preserve UD) 0 is in A, and (swapping the
   roles of the two users) |A| <= |B|.  A is grown in increasing order of its elements.
   Pruning (valid because alpha(G_A) is antimonotone in A): if A ⊆ A_f and (A_f,B) is a
   UD pair with |A_f| <= |B| then |A_f| <= |B| <= alpha(G_A), so |A_f||B| <= alpha(G_A)^2;
   prune when alpha(G_A)^2 < T or |A| > alpha(G_A). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32;
static int n, N, T;
static long long nodes = 0;
static int found = 0;
static int bestA[64], bestAk; static u32 bestB;
/* maximum independent set >= target? classic bitset branch and bound on <= 32 vertices */
static u32 adj[32];
static int bestsz; static u32 bestset;
static void mis(u32 cand, u32 cur, int cursz, int target){
  if (bestsz >= target) return;
  if (!cand){ if (cursz > bestsz){ bestsz = cursz; bestset = cur; } return; }
  /* bound: greedy clique cover of cand in the graph (independent set picks at most one per clique)*/
  u32 c = cand; int cover = 0;
  while (c){ int v = __builtin_ctz(c); u32 cl = (1u<<v); c &= ~cl; u32 common = adj[v] & c;
    while (common){ int w = __builtin_ctz(common); cl |= 1u<<w; c &= ~(1u<<w); common &= adj[w]; }
    cover++; }
  if (cursz + cover <= bestsz) return;
  int v = __builtin_ctz(cand);
  /* pick v of max degree within cand for branching? simple: lowest */
  mis(cand & ~(1u<<v) & ~adj[v], cur | (1u<<v), cursz+1, target);
  mis(cand & ~(1u<<v), cur, cursz, target);
}
static int alpha_of(int need, u32 *set){ bestsz = 0; bestset = 0; mis((N==32)?0xffffffffu:((1u<<N)-1), 0, 0, need); if(set)*set=bestset; return bestsz; }
static int A[64];
static void add_diff(int p, int q){ /* edges b -> b - p + q for b ⊇ p, b ∩ q = ∅ (p,q disjoint) */
  for (int b = 0; b < N; b++) if ((b & p) == p && (b & q) == 0){ int b2 = (b ^ p) | q; adj[b] |= 1u<<b2; adj[b2] |= 1u<<b; }
}
static void dfs(int k, int last){
  nodes++;
  u32 saved[32];
  for (int i = 0; i < N; i++) saved[i] = adj[i];
  for (int x = last+1; x < N; x++){
    for (int i = 0; i < k; i++){ int a = A[i]; add_diff(a & ~x, x & ~a); }
    A[k] = x;
    /* need alpha >= max(k+1, ceil(sqrt T)) */
    int need = k+1; int s = 1; while (s*s < T) s++; if (s > need) need = s;
    u32 set; int al = alpha_of(need, &set);
    if (al >= need){
      /* exact alpha for product check */
      int al2 = alpha_of(N+1, &set);
      if ((long long)(k+1)*al2 >= T && !found){ found = 1; bestAk = k+1; for(int i=0;i<=k;i++)bestA[i]=A[i]; bestB=set; }
      dfs(k+1, x);
    }
    for (int i = 0; i < N; i++) adj[i] = saved[i];
  }
}
int main(int argc, char **argv){
  n = atoi(argv[1]); T = atoi(argv[2]); N = 1<<n;
  for (int i = 0; i < N; i++) adj[i] = 0;
  A[0] = 0;
  /* also the singleton A={0}: alpha = N */
  if (N >= T){ found = 1; bestAk = 1; bestA[0]=0; bestB = (N==32)?0xffffffffu:((1u<<N)-1); }
  dfs(1, 0);
  printf("n=%d T=%d nodes=%lld found=%d\n", n, T, nodes, found);
  if (found){ printf("A(%d):", bestAk); for(int i=0;i<bestAk;i++) printf(" %d", bestA[i]); printf("\nB(%d):", __builtin_popcount(bestB));
    for (int b=0;b<N;b++) if (bestB>>b&1) printf(" %d", b); printf("\n"); }
  return 0;
}
