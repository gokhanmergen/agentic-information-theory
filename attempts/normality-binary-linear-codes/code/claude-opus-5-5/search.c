/*
 * search.c -- local search for an abnormal binary linear [n, n-r] code.
 *
 * The code is given by r x n parity-check columns h_0..h_{n-1} (full rank).
 * For each coordinate i, D_i = BFS distances in the Cayley graph of F_2^r with
 * generators {h_j : j != i}; R = max_s min(D_i(s), 1 + D_i(s^h_i)),
 * N^(i) = 1 + max_s (D_i(s) + D_i(s^h_i))   (same reduction as normbfs.c).
 *
 * Objective (minimised): acc = #{i : N^(i) <= 2R+1}, the number of acceptable
 * coordinates, among codes with R >= RMIN. An abnormal code has acc = 0.
 * Annealing objective (0 iff abnormal): sum over acceptable coordinates i of
 *   10 + max(0, R + 2 - R(shortened code at i)).
 * Moves: replace one column by a uniformly random nonzero vector (rank kept).
 * Simulated annealing with restarts.
 *
 * Usage: search n r RMIN iters seed [restarts]
 * Prints improvements; on acc == 0 prints the full column list and exits 0.
 * Build: cc -O3 -o search search.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int n, r;
static uint8_t *D;
static uint32_t *q;

static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static int bfs(const uint32_t *h, int skip) {
    size_t tot = (size_t)1 << r, hd = 0, tl = 0;
    memset(D, 0xFF, tot);
    q[tl++] = 0; D[0] = 0;
    while (hd < tl) {
        uint32_t s = q[hd++]; uint8_t ds = D[s] + 1;
        for (int j = 0; j < n; j++) if (j != skip) {
            uint32_t u = s ^ h[j];
            if (D[u] == 0xFF) { D[u] = ds; q[tl++] = u; }
        }
    }
    return tl == tot;
}

/* covering radius (all generators) */
static int covrad(const uint32_t *h) {
    if (!bfs(h, -1)) return -1;
    int m = 0; size_t tot = (size_t)1 << r;
    for (size_t s = 0; s < tot; s++) if (D[s] > m) m = D[s];
    return m;
}

static int lastRs; /* covering radius of the shortened code at the last coordinate */
static int normat(const uint32_t *h, int i) {
    if (!bfs(h, i)) return 1000; /* coordinate identically zero */
    int S = 0, M = 0; size_t tot = (size_t)1 << r; uint32_t hi = h[i];
    for (size_t s = 0; s < tot; s++) { int v = D[s] + D[s ^ hi]; if (v > S) S = v; if (D[s] > M) M = D[s]; }
    lastRs = M;
    return S + 1;
}

/* returns acc; fills N[]; sets *Rout; *sumN = annealing potential */
static int evaluate(const uint32_t *h, int *N, int *Rout, int *sumN) {
    int R = covrad(h);
    *Rout = R;
    if (R < 0) return 1000;
    int acc = 0, sN = 0;
    for (int i = 0; i < n; i++) {
        N[i] = normat(h, i);
        if (N[i] >= 1000) return 1000; /* zero coordinate: excluded by the problem */
        if (N[i] <= 2 * R + 1) acc++;
        /* potential: acceptable coordinates cost 10 plus the deficit of the
           shortened code's covering radius below R+2 (necessary for N^(i) >= 2R+2) */
        if (N[i] <= 2 * R + 1) sN += 10 + (lastRs < R + 2 ? R + 2 - lastRs : 0);
    }
    *sumN = sN;
    return acc;
}

static int rank_ok(const uint32_t *h) {
    uint32_t b[32] = {0};
    int rk = 0;
    for (int j = 0; j < n; j++) {
        uint32_t v = h[j];
        for (int t = r - 1; t >= 0 && v; t--) if (v >> t & 1) {
            if (b[t]) v ^= b[t]; else { b[t] = v; rk++; v = 0; }
        }
    }
    return rk == r;
}

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    n = atoi(argv[1]); r = atoi(argv[2]); int RMIN = atoi(argv[3]);
    long iters = atol(argv[4]); rs = strtoull(argv[5], 0, 10) * 2654435761ULL + 12345;
    int restarts = argc > 6 ? atoi(argv[6]) : 1;
    D = malloc((size_t)1 << r); q = malloc(((size_t)1 << r) * 4);
    uint32_t *h = malloc(n * 4), *h2 = malloc(n * 4);
    int *N = malloc(n * sizeof(int));
    uint32_t mask = (r == 32) ? 0xFFFFFFFFu : ((1u << r) - 1);
    int globalbest = 1 << 20;
    for (int rep = 0; rep < restarts; rep++) {
        do { for (int j = 0; j < n; j++) do h[j] = rnd() & mask; while (!h[j]); } while (!rank_ok(h));
        int R, sN; int acc = evaluate(h, N, &R, &sN);
        double cur = acc >= 1000 ? 1e9 : (R >= RMIN ? sN : 500 + (RMIN - R) * 10);
        double T = 1.0;
        for (long it = 0; it < iters; it++) {
            memcpy(h2, h, n * 4);
            int j = rnd() % n;
            do h2[j] = rnd() & mask; while (!h2[j]);
            if ((rnd() & 3) == 0) { int j2 = rnd() % n; do h2[j2] = rnd() & mask; while (!h2[j2]); }
            if (!rank_ok(h2)) continue;
            int R2, sN2; int acc2 = evaluate(h2, N, &R2, &sN2);
            double val = acc2 >= 1000 ? 1e9 : (R2 >= RMIN ? sN2 : 500 + (RMIN - R2) * 10);
            T = 3.0 * (1.0 - (double)it / iters) + 0.05;
            if (val <= cur || exp((cur - val) / T) > (double)(rnd() % 1000000) / 1e6) {
                memcpy(h, h2, n * 4); cur = val;
                if (R2 >= RMIN && acc2 < 1000 && acc2 < globalbest) {
                    globalbest = acc2;
                    printf("rep %d it %ld: R=%d acc=%d pot=%d\n", rep, it, R2, acc2, sN2);
                    fflush(stdout);
                }
                if (R2 >= RMIN && acc2 == 0) {
                    printf("ABNORMAL CANDIDATE n=%d r=%d R=%d cols:", n, r, R2);
                    for (int t = 0; t < n; t++) printf(" %u", h[t]);
                    printf("\nnorms:");
                    for (int t = 0; t < n; t++) printf(" %d", N[t]);
                    printf("\n");
                    return 0;
                }
            }
        }
        printf("rep %d end: cur=%.3f\n", rep, cur);
        fflush(stdout);
    }
    printf("best acc=%d\n", globalbest);
    return 0;
}
