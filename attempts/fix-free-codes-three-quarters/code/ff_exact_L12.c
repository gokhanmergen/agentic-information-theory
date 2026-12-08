/* Exact backtracking decision for one binary length profile (n_1..n_L), L <= 12: does a fix-free code exist?
   Complete search: the words of each length are chosen as an increasing sequence of integers (removes permutations
   within a length); branching order at each step is either increasing value or the greedy score (number of newly forbidden longer
   words, weighted 2^{L-j}); neither affects completeness.  The last length is not branched on: once all shorter words are
   placed, the profile is realizable iff at least n_L words of length L have no codeword as prefix or suffix.
   Pruning: after every placement, for every remaining length j, the number of available words must be >= remaining
   demand at j.  Node limit LIMIT (argument 1); argument 2 selects the branching order (0: increasing integer value, 1: greedy score) or 2 = randomized greedy
   restarts (LIMIT = number of restarts; can only report FOUND or LIMIT); prints FOUND (with pairwise re-check of the full code), NONE (exhaustive),
   or LIMIT.  Reads profiles "FAIL n_1 ... n_L" or "n_1 ... n_L" from stdin, one per line. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXL 12
static int L, need[MAXL + 1], clen[5000], cval[5000], nch, avail[MAXL + 1], first_len;
static uint16_t forb[MAXL + 1][1 << MAXL];
static long nodes, limit; static int order_mode = 0;
static void mark(int i, int c, int d) {
    for (int j = i; j <= L; j++) { int sh = j - i;
        for (int t = 0; t < (1 << sh); t++) { int w1 = (c << sh) | t, w2 = (t << i) | c;
            if (d > 0) { if (forb[j][w1]++ == 0) avail[j]--; if (w2 != w1 && forb[j][w2]++ == 0) avail[j]--; }
            else { if (--forb[j][w1] == 0) avail[j]++; if (w2 != w1 && --forb[j][w2] == 0) avail[j]++; } } }
}
static long score(int i, int c) {
    long sc = 0;
    for (int j = i + 1; j <= L; j++) { int sh = j - i; long nw = 0;
        for (int t = 0; t < (1 << sh); t++) { int w1 = (c << sh) | t, w2 = (t << i) | c;
            nw += (forb[j][w1] == 0) + (w2 != w1 && forb[j][w2] == 0); }
        sc += nw << (L - j); }
    return sc;
}
static int ok_rest(int i, int k) {
    if (avail[i] < need[i] - k) return 0;
    for (int j = i + 1; j <= L; j++) if (avail[j] < need[j]) return 0;
    return 1;
}
static int solve(int i, int k, int minw) {
    if (++nodes > limit) return -1;
    if (i == L) return avail[L] >= need[L];
    if (k == need[i]) return solve(i + 1, 0, 0);
    int lim = 1 << i; if (i == first_len && k == 0) lim = 1 << (i - 1);   /* complement symmetry */
    int n = 0; static int candbuf[MAXL + 1][1 << MAXL]; static long scbuf[MAXL + 1][1 << MAXL];
    int *cand = candbuf[i]; long *sc = scbuf[i];
    /* note: buffers are per length; recursion within the same length overwrites them, so copy locally */
    int *lc = malloc(sizeof(int) * (lim + 1)); long *ls = malloc(sizeof(long) * (lim + 1));
    for (int c = minw; c < lim; c++) if (!forb[i][c]) { lc[n] = c; ls[n] = order_mode ? score(i, c) : 0; n++; }
    (void)cand; (void)sc;
    /* insertion sort by score, ties by value */
    for (int a = 1; a < n; a++) { int c = lc[a]; long s = ls[a]; int b = a - 1;
        while (b >= 0 && ls[b] > s) { lc[b + 1] = lc[b]; ls[b + 1] = ls[b]; b--; } lc[b + 1] = c; ls[b + 1] = s; }
    int res = 0;
    for (int a = 0; a < n && res == 0; a++) {
        int c = lc[a];
        mark(i, c, +1); clen[nch] = i; cval[nch] = c; nch++;
        if (ok_rest(i, k + 1)) res = solve(i, k + 1, c + 1);
        if (res != 1) { nch--; mark(i, c, -1); }
    }
    free(lc); free(ls);
    return res;
}
/* Mode 2: randomized greedy with restarts (incomplete; used only to find witnesses).  Each restart builds the code
   shortest-first; at each step it picks uniformly among the free words whose score is within TOL of the minimum
   (TOL = 0 on even restarts, the score of one newly forbidden length-L word on odd restarts). */
static unsigned long long rng = 88172645463325252ULL;
static inline unsigned rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (unsigned)rng; }
static int randomized(long restarts) {
    for (long r = 0; r < restarts; r++) {
        memset(forb, 0, sizeof forb); for (int j = 1; j <= L; j++) avail[j] = 1 << j; nch = 0;
        long tol = (r & 1) ? 1 : 0; int ok = 1;
        for (int i = 1; i < L && ok; i++) for (int k = 0; k < need[i] && ok; k++) {
            long best = -1; int bc = -1, ties = 0;
            for (int c = 0; c < (1 << i); c++) { if (forb[i][c]) continue; long sc = score(i, c);
                if (best < 0 || sc < best - tol) { best = sc; bc = c; ties = 1; }
                else if (sc <= best + tol) { if (sc < best) best = sc; if (rnd() % (++ties) == 0) bc = c; } }
            if (bc < 0) { ok = 0; break; }
            mark(i, bc, +1); clen[nch] = i; cval[nch] = bc; nch++;
        }
        nodes = r + 1;
        if (ok && avail[L] >= need[L]) return 1;
    }
    return -1;
}
static int recheck(int n) {
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) { if (a == b) continue;
        int la = clen[a], lb = clen[b]; if (la > lb) continue;
        if (la == lb) { if (cval[a] == cval[b]) return 0; continue; }
        if ((cval[b] >> (lb - la)) == cval[a] || (cval[b] & ((1 << la) - 1)) == cval[a]) return 0; }
    return 1;
}
int main(int argc, char **argv) {
    limit = argc > 1 ? atol(argv[1]) : 1000000; order_mode = argc > 2 ? atoi(argv[2]) : 0;
    char line[4096]; long found = 0, none = 0, lim = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *p = line; if (!strncmp(p, "FAIL", 4)) p += 4;
        int v[64], m = 0; char *e; long x;
        while ((x = strtol(p, &e, 10)), e != p) { v[m++] = (int)x; p = e; }
        if (m == 0) continue;
        L = m; for (int i = 1; i <= L; i++) need[i] = v[i - 1];
        memset(forb, 0, sizeof forb); for (int j = 1; j <= L; j++) avail[j] = 1 << j;
        first_len = 1; while (first_len < L && need[first_len] == 0) first_len++;
        nch = 0; nodes = 0;
        int r = order_mode == 2 ? randomized(limit) : solve(1, 0, 0);
        printf("profile"); for (int i = 1; i <= L; i++) printf(" %d", need[i]);
        if (r == 1) {
            int m2 = nch; for (int w = 0, t = 0; w < (1 << L) && t < need[L]; w++) if (!forb[L][w]) { clen[m2] = L; cval[m2] = w; m2++; t++; }
            if (m2 - nch != need[L] || !recheck(m2)) { printf(": RECHECK FAIL\n"); return 1; }
            printf(": FOUND (%d words, %ld nodes)\n", m2, nodes); found++;
        } else if (r == 0) { printf(": NONE (exhaustive, %ld nodes)\n", nodes); none++; }
        else { printf(": LIMIT (%ld nodes)\n", nodes); lim++; }
        fflush(stdout);
    }
    printf("TOTAL found=%ld none=%ld limit=%ld\n", found, none, lim);
    return 0;
}
