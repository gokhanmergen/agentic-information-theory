/* Independent exhaustive check of the binary 3/4 fix-free conjecture for maximum length <= L (L <= 9).
   Enumerates every profile (n_1..n_L), n_L >= 1, with sum n_i 2^{L-i} = 3*2^{L-2} (K = 3/4 exactly; every profile with
   K <= 3/4 and max length L is dominated by one of these after padding with length-L words, and dropping words keeps
   fix-freeness).  Construction: words are chosen length by length (shortest first) by a greedy rule that differs from the
   2026-11-30 solver: among available words of the current length it minimizes the WEIGHTED number of newly forbidden words
   at all longer lengths j, weight 2^{-j} * [remaining demand at j > 0]... we use the simpler future-mass weight
   sum_{j>i} 2^{L-j} * |new forbidden at length j| restricted to lengths j <= L.  The search tree is shared across
   profiles (state after the first c words at length i is reused).  A profile counts as verified when at the last length
   the number of available words is >= n_L; every produced code is re-checked from scratch for fix-freeness (prefix and
   suffix relations between all pairs) when VERIFY=1.  Profiles where the greedy fails are reported and then retried with
   randomized tie-breaking + 2000 restarts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXL 9
static int L;
typedef struct { uint64_t b[8]; } bits;   /* up to 512 bits */
static inline int getb(const bits *s, int i) { return (s->b[i >> 6] >> (i & 63)) & 1; }
static inline void setb(bits *s, int i) { s->b[i >> 6] |= 1ULL << (i & 63); }
typedef struct { bits F[MAXL + 1]; int cnt[MAXL + 1]; } state;   /* F[j]: forbidden words of length j; cnt[j]: |F[j]| */
static int nwords[MAXL + 1], codes[MAXL + 1][600], ncodes;  /* chosen codes for re-check */
static int clen[2000], cval[2000];
static unsigned long long rng = 88172645463325252ULL;
static inline unsigned rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (unsigned)rng; }
/* add codeword c of length i: forbid at every length j >= i all words with c as prefix or as suffix */
static void add_word(state *s, int i, int c) {
    for (int j = i; j <= L; j++) {
        int sh = j - i;
        for (int t = 0; t < (1 << sh); t++) {
            int w1 = (c << sh) | t, w2 = (t << i) | c;
            if (!getb(&s->F[j], w1)) { setb(&s->F[j], w1); s->cnt[j]++; }
            if (!getb(&s->F[j], w2)) { setb(&s->F[j], w2); s->cnt[j]++; }
        }
    }
}
static long score(const state *s, int i, int c) {   /* future-mass-weighted number of newly forbidden words */
    long sc = 0;
    for (int j = i + 1; j <= L; j++) {
        int sh = j - i; long nw = 0;
        for (int t = 0; t < (1 << sh); t++) {
            int w1 = (c << sh) | t, w2 = (t << i) | c;
            int f1 = !getb(&s->F[j], w1), f2 = !getb(&s->F[j], w2);
            nw += f1 + (f2 && w2 != w1);
        }
        sc += nw << (L - j);
    }
    return sc;
}
static int pick(const state *s, int i, int randomize) {
    long best = -1; int bc = -1, ties = 0;
    for (int c = 0; c < (1 << i); c++) {
        if (getb(&s->F[i], c)) continue;
        long sc = score(s, i, c);
        if (best < 0 || sc < best) { best = sc; bc = c; ties = 1; }
        else if (randomize && sc == best && rnd() % (++ties) == 0) bc = c;
    }
    return bc;
}
static int recheck(int n) {  /* pairwise prefix/suffix check */
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) {
        if (a == b) continue;
        int la = clen[a], lb = clen[b];
        if (la > lb) continue;
        if (la == lb) { if (cval[a] == cval[b]) return 0; continue; }
        if ((cval[b] >> (lb - la)) == cval[a]) return 0;
        if ((cval[b] & ((1 << la) - 1)) == cval[a]) return 0;
    }
    return 1;
}
static long nprof = 0, nok = 0, nfail = 0;
static int prof[MAXL + 1];
static int failed[100000][MAXL + 1]; static int nfailed = 0;
static int try_random(const int *p, int restarts) {
    for (int r = 0; r < restarts; r++) {
        state s; memset(&s, 0, sizeof s); int n = 0, ok = 1;
        for (int i = 1; i <= L && ok; i++)
            for (int k = 0; k < p[i]; k++) {
                int c = pick(&s, i, 1);
                if (c < 0) { ok = 0; break; }
                add_word(&s, i, c); clen[n] = i; cval[n] = c; n++;
            }
        if (ok && recheck(n)) return 1;
    }
    return 0;
}
/* DFS over lengths with shared state; budget in units of 2^{L-i} */
static void dfs(int i, state *s, int budget, int n, int dead) {
    if (i == L) {
        if (budget < 1) return;               /* need n_L >= 1 */
        nprof++; prof[L] = budget;
        if (dead) { nfail++; if (nfailed < 100000) { memcpy(failed[nfailed], prof, sizeof prof); nfailed++; } return; }
        int avail = (1 << L) - s->cnt[L];
        if (avail >= budget) {
            /* complete and re-check */
            int m = n; for (int c = 0, k = 0; c < (1 << L) && k < budget; c++) if (!getb(&s->F[L], c)) { clen[m] = L; cval[m] = c; m++; k++; }
            if (recheck(m)) nok++; else { fprintf(stderr, "RECHECK FAILED\n"); exit(1); }
        } else { nfail++; if (nfailed < 100000) { memcpy(failed[nfailed], prof, sizeof prof); nfailed++; } }
        return;
    }
    int unit = 1 << (L - i);
    state cur = *s; int m = n;
    for (int k = 0; ; k++) {
        prof[i] = k;
        dfs(i + 1, &cur, budget - k * unit, m, dead);
        if ((k + 1) * unit > budget - 1) break;   /* leave room for n_L >= 1 */
        if (!dead) {
            int c = pick(&cur, i, 0);
            if (c < 0) dead = 1;                   /* greedy state exhausted: remaining profiles in this subtree go to the failure list */
            else { add_word(&cur, i, c); clen[m] = i; cval[m] = c; m++; }
        }
    }
}
int main(int argc, char **argv) {
    L = argc > 1 ? atoi(argv[1]) : 8;
    state s; memset(&s, 0, sizeof s);
    dfs(1, &s, 3 << (L - 2), 0, 0);
    printf("L=%d: profiles=%ld  greedy-verified=%ld  greedy-failed=%ld\n", L, nprof, nok, nfail);
    long rescued = 0;
    for (int f = 0; f < nfailed; f++) {
        if (try_random(failed[f], 2000)) rescued++;
        else { printf("  UNRESOLVED profile:"); for (int i = 1; i <= L; i++) printf(" %d", failed[f][i]); printf("\n"); }
    }
    printf("L=%d: randomized restarts rescued %ld of %ld; total verified %ld / %ld\n", L, rescued, (long)nfailed, nok + rescued, nprof);
    return 0;
}
