/* Exhaustive check of the coordinate-doubling formula for binary linear codes.
   Codes: H = [I_r | A], A a multiset (nondecreasing list) of n-r nonzero columns in F_2^r.
   This reaches every [n, n-r] code with a full-rank parity-check matrix up to coordinate
   permutation (codes with an identically-zero coordinate are skipped).
   For each coordinate i let Dm(s) be the coset-weight function of the code shortened at i
   (BFS in the Cayley graph of F_2^r with generators h_k, k != i).  For a syndrome s,
   p0 = Dm(s) = d(x, C_0), p1 = 1 + Dm(s ^ h_i) = d(x, C_1)  (x any word with Hx = s).
   R = max_s min(p0,p1), N_i = max_s (p0+p1),
   T_i = max_s min(max(p0,p1), min(p0,p1)+1) = covering radius of C with coordinate i doubled.
   Checks: (1) N_i <= 2 T_i  (both copies of i acceptable in the doubled code);
           (2) T_i == min(R+1, ceil(N_i/2)).
   Usage: doubling_check n r                                                          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, r, cols[64];
static long long hist[8][4], bad1 = 0, bad2 = 0, ncodes = 0;
static int Dm[1 << 12], q[1 << 12];
static void process(void) {
  int S = 1 << r;
  int R = -1, Ns[64], Ts[64];
  for (int i = 0; i < n; i++) {
    for (int s = 0; s < S; s++) Dm[s] = -1;
    int h = 0, t = 0; Dm[0] = 0; q[t++] = 0;
    while (h < t) { int u = q[h++]; for (int k = 0; k < n; k++) if (k != i) { int v = u ^ cols[k]; if (Dm[v] < 0) { Dm[v] = Dm[u] + 1; q[t++] = v; } } }
    if (Dm[cols[i]] < 0) return; /* coordinate i identically zero in C: excluded, as in the frozen statement */
    int Ri = 0, N = 0, T = 0;
    for (int s = 0; s < S; s++) {
      int p0 = Dm[s], p1 = Dm[s ^ cols[i]];
      if (p0 < 0) p0 = 1000; if (p1 < 0) p1 = 1000; else p1 += 1;
      int mn = p0 < p1 ? p0 : p1, mx = p0 < p1 ? p1 : p0;
      if (mn > Ri) Ri = mn; if (p0 + p1 > N) N = p0 + p1;
      int tt = mx < mn + 1 ? mx : mn + 1; if (tt > T) T = tt;
    }
    if (R < 0) R = Ri; else if (R != Ri) { fprintf(stderr, "R mismatch\n"); exit(1); }
    Ns[i] = N; Ts[i] = T;
  }
  ncodes++;
  for (int i = 0; i < n; i++) {
    int dN = Ns[i] - 2 * R, dT = Ts[i] - R;
    if (dN >= 0 && dN < 8 && dT >= 0 && dT < 4) hist[dN][dT]++; else { printf("out of range dN=%d dT=%d\n", dN, dT); }
    int ceilh = (Ns[i] + 1) / 2, pred = (R + 1 < ceilh) ? R + 1 : ceilh;
    if (Ns[i] > 2 * Ts[i]) { bad1++; printf("TWIN-UNACCEPTABLE i=%d R=%d N=%d T=%d cols:", i, R, Ns[i], Ts[i]); for (int k = 0; k < n; k++) printf(" %d", cols[k]); printf("\n"); }
    if (Ts[i] != pred) { bad2++; printf("FORMULA-FAIL i=%d R=%d N=%d T=%d cols:", i, R, Ns[i], Ts[i]); for (int k = 0; k < n; k++) printf(" %d", cols[k]); printf("\n"); }
  }
}
static void rec(int pos, int minv) {
  if (pos == n) { process(); return; }
  for (int v = minv; v < (1 << r); v++) { cols[pos] = v; rec(pos + 1, v); }
}
int main(int argc, char **argv) {
  n = atoi(argv[1]); r = atoi(argv[2]);
  for (int t = 0; t < r; t++) cols[t] = 1 << t;
  rec(r, 1);
  printf("n=%d r=%d codes=%lld  bad_twin=%lld bad_formula=%lld\n", n, r, ncodes, bad1, bad2);
  for (int a = 0; a < 8; a++) for (int b = 0; b < 4; b++) if (hist[a][b]) printf("  (N-2R=%d, R(D)-R=%d): %lld\n", a, b, hist[a][b]);
  return 0;
}
