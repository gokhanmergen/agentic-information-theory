/*
 * normbfs.c -- covering radius and norm of a binary linear code via BFS on the
 * Cayley (coset) graph of F_2^r, r = n - k.
 *
 * Input (stdin), one code per line:
 *     tag n r h_0 h_1 ... h_{n-1} m i_1 ... i_m
 * where h_j in [0, 2^r) is column j of a full-rank r x n parity-check matrix H
 * (bit t of h_j = H[t][j]) and i_1..i_m are the coordinates at which the norm
 * is requested (m = 0 means "all coordinates").
 *
 * For a coordinate i let D_i(s) = min{ wt(x) : Hx = s, x_i = 0 } (BFS distance
 * in the Cayley graph with generator set {h_j : j != i}). Then
 *     d(x, C) = min( D_i(s), 1 + D_i(s ^ h_i) ),    s = Hx,
 *     d(x, C_0^(i)) + d(x, C_1^(i)) = 1 + D_i(s) + D_i(s ^ h_i)
 * (whatever x_i is), hence
 *     R      = max_s min( D_i(s), 1 + D_i(s ^ h_i) ),
 *     N^(i)  = 1 + max_s ( D_i(s) + D_i(s ^ h_i) ).
 *
 * Output, one line per (code, coordinate):
 *     tag i R N^(i) verdict
 * verdict = "ok" if N^(i) <= 2R+1 (coordinate acceptable) else "BAD".
 * D_i is computed by a word-parallel bitset BFS (r >= 7) or a plain byte
 * BFS (option -b, or r < 7) -- the two are independent implementations.
 *
 * Build: cc -O3 -march=native -o normbfs normbfs.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static const uint64_t MSK[6] = {
    0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
    0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL};

/* permute bits of x: bit b -> bit b ^ gl */
static inline uint64_t bperm(uint64_t x, unsigned gl) {
    for (int j = 0; j < 6; j++)
        if (gl >> j & 1) {
            unsigned s = 1u << j;
            x = ((x & MSK[j]) << s) | ((x >> s) & MSK[j]);
        }
    return x;
}

static uint8_t *D;          /* distances, size 2^r */
static uint64_t *F, *NX, *V; /* bitsets, 2^(r-6) words */

/* BFS from 0 with generator list g[0..ng-1]; fills D. returns max distance,
   or -1 if some vertex is unreachable */
static int bfs_bitset(int r, const uint32_t *g, int ng) {
    size_t nw = (size_t)1 << (r - 6);
    memset(F, 0, nw * 8); memset(V, 0, nw * 8);
    memset(D, 0xFF, (size_t)1 << r);
    F[0] = 1; V[0] = 1; D[0] = 0;
    size_t seen = 1, tot = (size_t)1 << r;
    int t = 0;
    while (1) {
        memset(NX, 0, nw * 8);
        for (int a = 0; a < ng; a++) {
            size_t gh = g[a] >> 6; unsigned gl = g[a] & 63;
            for (size_t w = 0; w < nw; w++) {
                uint64_t f = F[w ^ gh];
                if (f) NX[w] |= bperm(f, gl);
            }
        }
        size_t cnt = 0;
        for (size_t w = 0; w < nw; w++) {
            uint64_t x = NX[w] & ~V[w];
            NX[w] = x;
            if (x) {
                V[w] |= x;
                while (x) {
                    int b = __builtin_ctzll(x);
                    D[(w << 6) | b] = (uint8_t)(t + 1);
                    x &= x - 1; cnt++;
                }
            }
        }
        if (!cnt) break;
        seen += cnt; t++;
        uint64_t *tmp = F; F = NX; NX = tmp;
    }
    return seen == tot ? t : -1;
}

static int bfs_byte(int r, const uint32_t *g, int ng) {
    size_t tot = (size_t)1 << r;
    uint32_t *q = malloc(tot * 4);
    memset(D, 0xFF, tot);
    size_t h = 0, tl = 0;
    q[tl++] = 0; D[0] = 0;
    int mx = 0;
    while (h < tl) {
        uint32_t s = q[h++];
        for (int a = 0; a < ng; a++) {
            uint32_t u = s ^ g[a];
            if (D[u] == 0xFF) { D[u] = D[s] + 1; if (D[u] > mx) mx = D[u]; q[tl++] = u; }
        }
    }
    free(q);
    return tl == tot ? mx : -1;
}

int main(int argc, char **argv) {
    int force_byte = (argc > 1 && strcmp(argv[1], "-b") == 0);
    int printhist = (argc > 1 && strcmp(argv[1], "-h") == 0);
    char tag[256];
    int allocr = -1;
    while (scanf("%255s", tag) == 1) {
        int n, r;
        if (scanf("%d %d", &n, &r) != 2) return 1;
        uint32_t *h = malloc(n * 4), *g = malloc(n * 4);
        for (int j = 0; j < n; j++) if (scanf("%u", &h[j]) != 1) return 1;
        int m; if (scanf("%d", &m) != 1) return 1;
        int *co = malloc((m ? m : n) * sizeof(int));
        if (m) { for (int j = 0; j < m; j++) if (scanf("%d", &co[j]) != 1) return 1; }
        else { for (int j = 0; j < n; j++) co[j] = j; m = n; }
        if (r > 32 || r < 1) { fprintf(stderr, "bad r\n"); return 1; }
        if (r != allocr) {
            free(D); free(F); free(NX); free(V);
            D = malloc((size_t)1 << r);
            size_t nw = r >= 6 ? ((size_t)1 << (r - 6)) : 1;
            F = malloc(nw * 8); NX = malloc(nw * 8); V = malloc(nw * 8);
            allocr = r;
        }
        for (int c = 0; c < m; c++) {
            int i = co[c], ng = 0;
            for (int j = 0; j < n; j++) if (j != i) g[ng++] = h[j];
            int mx = (r >= 7 && !force_byte) ? bfs_bitset(r, g, ng) : bfs_byte(r, g, ng);
            if (mx < 0) { printf("%s %d unreachable\n", tag, i); fflush(stdout); continue; }
            uint32_t hi = h[i];
            static uint64_t hist[64][64];
            memset(hist, 0, sizeof hist);
            size_t tot = (size_t)1 << r;
            int R = 0, S = 0;
            for (size_t s = 0; s < tot; s++) {
                int a = D[s], b = D[s ^ hi];
                hist[a][b]++;
            }
            for (int a = 0; a < 64; a++) for (int b = 0; b < 64; b++) if (hist[a][b]) {
                int dc = a < b + 1 ? a : b + 1;
                if (dc > R) R = dc;
                if (a + b > S) S = a + b;
            }
            int N = S + 1;
            printf("%s %d R=%d N=%d %s\n", tag, i, R, N, N <= 2 * R + 1 ? "ok" : "BAD");
            if (printhist) {
                for (int a = 0; a < 64; a++) for (int b = 0; b < 64; b++) if (hist[a][b])
                    printf("  D(s)=%d D(s^h)=%d count=%llu\n", a, b, (unsigned long long)hist[a][b]);
            }
            fflush(stdout);
        }
        free(h); free(g); free(co);
    }
    return 0;
}
