/* Simulated-annealing search for minrank_q(G) <= r  (q prime <= 13, r <= 10).
 *
 * minrank_q(G) <= r  iff  exist v_1..v_n in F_q^r with v_i not in span{v_j : j != i, j non-adjacent to i}.
 * Input (stdin): n q r iters seed restarts, then n rows of n 0/1 adjacency entries.
 * Output: "FOUND" followed by n lines of r coordinates, or "NOTFOUND best=<violations>".
 * Build: cc -O2 -o ls_minrank ls_minrank.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static int n, q, r;
static int adj[64][64];
static int nonnb[64][64], nnn[64];
static int V[64][10];
static int bad[64];
static unsigned long long rs;
static inline unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int inv[16];

/* is v in span of rows S (cnt rows) over F_q ? */
static int in_span(const int *v, int idx_i) {
    int B[64][10], rows = 0, piv[10], np = 0;
    for (int t = 0; t < nnn[idx_i]; t++) { memcpy(B[rows], V[nonnb[idx_i][t]], sizeof(int) * r); rows++; }
    int rk = 0;
    for (int c = 0; c < r && rk < rows; c++) {
        int p = -1;
        for (int i = rk; i < rows; i++) if (B[i][c]) { p = i; break; }
        if (p < 0) continue;
        if (p != rk) for (int j = 0; j < r; j++) { int t = B[p][j]; B[p][j] = B[rk][j]; B[rk][j] = t; }
        int iv = inv[B[rk][c]];
        for (int j = 0; j < r; j++) B[rk][j] = (B[rk][j] * iv) % q;
        for (int i = 0; i < rows; i++) if (i != rk && B[i][c]) {
            int f = B[i][c];
            for (int j = 0; j < r; j++) B[i][j] = ((B[i][j] - f * B[rk][j]) % q + q) % q;
        }
        piv[np++] = c; rk++;
    }
    int w[10]; memcpy(w, v, sizeof(int) * r);
    for (int t = 0; t < np; t++) { int c = piv[t]; if (w[c]) { int f = w[c]; for (int j = 0; j < r; j++) w[j] = ((w[j] - f * B[t][j]) % q + q) % q; } }
    for (int j = 0; j < r; j++) if (w[j]) return 0;
    return 1;
}

static int total_bad(void) { int s = 0; for (int i = 0; i < n; i++) { bad[i] = in_span(V[i], i); s += bad[i]; } return s; }

int main(void) {
    long iters; int restarts; unsigned long long seed;
    if (scanf("%d %d %d %ld %llu %d", &n, &q, &r, &iters, &seed, &restarts) != 6) return 1;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) scanf("%d", &adj[i][j]);
    for (int a = 1; a < q; a++) for (int b = 1; b < q; b++) if (a * b % q == 1) inv[a] = b;
    for (int i = 0; i < n; i++) { nnn[i] = 0; for (int j = 0; j < n; j++) if (j != i && !adj[i][j]) nonnb[i][nnn[i]++] = j; }
    rs = seed * 2654435761ULL + 88172645463325252ULL;
    int bestever = n + 1;
    for (int rep = 0; rep < restarts; rep++) {
        for (int i = 0; i < n; i++) { do { for (int j = 0; j < r; j++) V[i][j] = rnd() % q; } while (0); }
        int cost = total_bad();
        double T = 2.0;
        for (long it = 0; it < iters && cost > 0; it++) {
            int x = rnd() % n;
            /* bias: half the time pick a bad vertex or one of its non-neighbours */
            if (rnd() & 1) { int b; int tries = 0; do { b = rnd() % n; } while (!bad[b] && ++tries < 50); if (bad[b]) { int k = rnd() % (nnn[b] + 1); x = (k == nnn[b]) ? b : nonnb[b][k]; } }
            int old[10]; memcpy(old, V[x], sizeof(int) * r);
            int oldbad[64]; memcpy(oldbad, bad, sizeof(int) * n);
            if (rnd() % 3 == 0) { int j = rnd() % r; V[x][j] = (V[x][j] + 1 + rnd() % (q - 1)) % q; }
            else for (int j = 0; j < r; j++) V[x][j] = rnd() % q;
            int nc = cost;
            /* affected: x and all i with x in nonnb[i] (i.e. i non-adjacent to x) */
            nc -= bad[x]; bad[x] = in_span(V[x], x); nc += bad[x];
            for (int t = 0; t < nnn[x]; t++) { int i = nonnb[x][t]; nc -= bad[i]; bad[i] = in_span(V[i], i); nc += bad[i]; }
            int d = nc - cost;
            if (d <= 0 || (double)(rnd() % 1000000) / 1e6 < exp(-d / T)) cost = nc;
            else { memcpy(V[x], old, sizeof(int) * r); memcpy(bad, oldbad, sizeof(int) * n); }
            T *= 0.99995; if (T < 0.08) T = 0.08;
        }
        if (cost < bestever) bestever = cost;
        if (cost == 0) {
            printf("FOUND\n");
            for (int i = 0; i < n; i++) { for (int j = 0; j < r; j++) printf("%d ", V[i][j]); printf("\n"); }
            return 0;
        }
    }
    printf("NOTFOUND best=%d\n", bestever);
    return 0;
}
