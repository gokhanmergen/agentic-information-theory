/* Exact backtracking decision for one length profile (n_1..n_L), L <= 9: does a binary fix-free code exist?
   Words of each length are chosen in increasing numeric order (removes permutations within a length); the first
   nonempty length's first word is restricted to start with 0 (complement symmetry).  Pruning: after every placement,
   for every remaining length j the number of available words (not having a chosen word as prefix or suffix) must be
   >= the remaining demand at j (availability only shrinks).  Prints a re-checked witness or 'NONE'.
   Usage: ff_exact n_1 ... n_L */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int L, need[10], chosen_len[700], chosen_val[700], nch;
static uint8_t forb[10][512];
static long nodes = 0;
static int availcount(int j) { int c = 0; for (int w = 0; w < (1 << j); w++) c += !forb[j][w]; return c; }
static void mark(int i, int c, int delta) {   /* delta = +1 add, -1 remove (counts) */
    for (int j = i; j <= L; j++) { int sh = j - i;
        for (int t = 0; t < (1 << sh); t++) { int w1 = (c << sh) | t, w2 = (t << i) | c;
            forb[j][w1] += delta; if (w2 != w1) forb[j][w2] += delta; } }
}
static int feasible_rest(int i, int k) {  /* after placing k words at length i */
    if (availcount(i) < need[i] - k) return 0;
    for (int j = i + 1; j <= L; j++) if (availcount(j) < need[j]) return 0;
    return 1;
}
static int first_len;
static int solve(int i, int k, int minw) {
    nodes++;
    if (i > L) return 1;
    if (k == need[i]) return solve(i + 1, 0, 0);
    int lim = (1 << i);
    if (i == first_len && k == 0) lim = 1 << (i - 1);   /* first word starts with 0 */
    for (int c = minw; c < lim; c++) {
        if (forb[i][c]) continue;
        mark(i, c, +1); chosen_len[nch] = i; chosen_val[nch] = c; nch++;
        if (feasible_rest(i, k + 1) && solve(i, k + 1, c + 1)) return 1;
        nch--; mark(i, c, -1);
    }
    return 0;
}
int main(int argc, char **argv) {
    L = argc - 1; for (int i = 1; i <= L; i++) need[i] = atoi(argv[i]);
    first_len = 1; while (first_len <= L && need[first_len] == 0) first_len++;
    memset(forb, 0, sizeof forb);
    int ok = solve(1, 0, 0);
    printf("profile"); for (int i = 1; i <= L; i++) printf(" %d", need[i]);
    if (!ok) { printf(": NONE (exhaustive, %ld nodes)\n", nodes); return 0; }
    /* re-check */
    for (int a = 0; a < nch; a++) for (int b = 0; b < nch; b++) if (a != b) {
        int la = chosen_len[a], lb = chosen_len[b]; if (la > lb) continue;
        if (la == lb) { if (chosen_val[a] == chosen_val[b]) { puts(" RECHECK FAIL"); return 1; } continue; }
        if ((chosen_val[b] >> (lb - la)) == chosen_val[a] || (chosen_val[b] & ((1 << la) - 1)) == chosen_val[a]) { puts(" RECHECK FAIL"); return 1; }
    }
    printf(": fix-free code found and re-checked (%d words, %ld nodes)\n", nch, nodes);
    return 0;
}
