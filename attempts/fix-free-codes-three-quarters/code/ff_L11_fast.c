/* Exhaustive check of the binary 3/4 fix-free conjecture at maximum length L (L <= 11).
   Enumerates every (n_1..n_{L-1}) with sum_{i<L} n_i 2^{L-i} <= 3*2^{L-2} - 1; n_L := 3*2^{L-2} - that sum >= 1.
   These are exactly the profiles with Kraft sum 3/4 and maximum length L; every profile with K <= 3/4 and maximum
   length L is dominated by one of them (pad with length-L words), and deleting words preserves fix-freeness.
   Shared-prefix DFS, shortest lengths first; a profile is verified when the code built for lengths < L leaves at least
   n_L words of length L that have no codeword as prefix or suffix.
   Greedy rule: among free words of the current length i, minimise sum_{j>i} 2^{L-j} * #(newly forbidden words of length j).
   Independent checks: (a) every inserted word is tested against a separate codeword-membership table (no proper prefix or
   suffix of it, and not itself, is already a codeword); (b) at a deterministic sample of leaves the whole code (including
   n_L chosen length-L words) is re-checked pairwise from scratch, and the free count at length L is recomputed from the
   codeword list.  Profiles that fail are written to stdout as "FAIL n_1 ... n_L" for the fallback solver.
   Usage: ff_fast L [P id [FAST [SPLITD]]]  (process id of P processes handles the depth-SPLITD subtrees round robin;
   FAST=1 uses bucket bitsets at level L-1 with exactly the same choices as the plain scan, FAST=0 the plain scan) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXL 11
#define W 32
static int L, P = 1, ID = 0, SPLITD = 6, FAST = 1;
typedef struct { uint64_t b[W]; } bits;
static inline int getb(const bits *s, int i) { return (s->b[i >> 6] >> (i & 63)) & 1; }
static inline void setb(bits *s, int i) { s->b[i >> 6] |= 1ULL << (i & 63); }
typedef struct { bits F[MAXL + 1]; int cnt[MAXL + 1]; } state;
static uint8_t member[MAXL + 1][1 << MAXL];
static int clen[8192], cval[8192];
static long nprof = 0, nok = 0, nfail = 0, nsample = 0, splitctr = 0;
static int prof[MAXL + 1];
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
static long score(const state *s, int i, int c) {
    long sc = 0;
    for (int j = i + 1; j <= L; j++) {
        int sh = j - i; long nw = 0;
        for (int t = 0; t < (1 << sh); t++) {
            int w1 = (c << sh) | t, w2 = (t << i) | c;
            nw += !getb(&s->F[j], w1) + (!getb(&s->F[j], w2) && w2 != w1);
        }
        sc += nw << (L - j);
    }
    return sc;
}
static int pick(const state *s, int i) {
    long best = -1; int bc = -1;
    for (int c = 0; c < (1 << i); c++) {
        if (getb(&s->F[i], c)) continue;
        long sc = score(s, i, c);
        if (best < 0 || sc < best) { best = sc; bc = c; }
    }
    return bc;
}
static void member_insert(int i, int c) {   /* independent check (a) */
    if (member[i][c]) { fprintf(stderr, "DUPLICATE\n"); exit(2); }
    for (int l = 1; l < i; l++) {
        if (member[l][c >> (i - l)] || member[l][c & ((1 << l) - 1)]) { fprintf(stderr, "PREFIX/SUFFIX VIOLATION\n"); exit(2); }
    }
    member[i][c] = 1;
}
static int recheck(int n) {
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
static void sample_check(int n, int need) {   /* independent check (b) */
    int free_cnt = 0, m = n;
    for (int w = 0; w < (1 << L); w++) {
        int ok = 1;
        for (int a = 0; a < n && ok; a++) { int la = clen[a];
            if ((w >> (L - la)) == cval[a] || (w & ((1 << la) - 1)) == cval[a]) ok = 0; }
        if (ok) { free_cnt++; if (m - n < need) { clen[m] = L; cval[m] = w; m++; } }
    }
    if (free_cnt < need || m - n != need || !recheck(m)) { fprintf(stderr, "SAMPLE RECHECK FAILED\n"); exit(3); }
    nsample++;
}
static void report_fail(void) {
    nfail++; printf("FAIL"); for (int i = 1; i <= L; i++) printf(" %d", prof[i]); printf("\n");
}

/* Last intermediate level i = L-1, using bucket bitsets (same rule and tie-break as pick(): minimum score, then
   smallest integer value; at this level score = number of new forbidden length-L words, 0..4). */
static uint64_t bucket[5][W / 2];
static int scr[1 << (MAXL - 1)];
static inline void bset(int s, int c) { bucket[s][c >> 6] |= 1ULL << (c & 63); }
static inline void bclr(int s, int c) { bucket[s][c >> 6] &= ~(1ULL << (c & 63)); }
static int calc_score(const state *s, int c) {
    int hi = 1 << (L - 1), x[4] = { c << 1, (c << 1) | 1, c, c | hi }, sc = 0;
    for (int a = 0; a < 4; a++) { int dup = 0; for (int b = 0; b < a; b++) if (x[b] == x[a]) dup = 1;
        if (!dup && !getb(&s->F[L], x[a])) sc++; }
    return sc;
}
static void leaf_level(state *s0, int budget, int n, int dead) {
    int i = L - 1, nw = ((1 << i) + 63) / 64, m = n;
    state cur = *s0;
    if (!dead) {
        memset(bucket, 0, sizeof bucket);
        for (int c = 0; c < (1 << i); c++) if (!getb(&cur.F[i], c)) { scr[c] = calc_score(&cur, c); bset(scr[c], c); }
    }
    int hi = 1 << (L - 1), mask = hi - 1;
    for (int k = 0; ; k++) {
        prof[i] = k;
        int b = budget - 2 * k;              /* n_L */
        if (b < 1) break;
        prof[L] = b; nprof++;
        if (dead) report_fail();
        else if ((1 << L) - cur.cnt[L] >= b) { nok++; if ((nprof & 8191) == 1) sample_check(m, b); }
        else report_fail();
        if (2 * (k + 1) > budget - 1) break;
        if (!dead) {
            int c = -1;
            for (int sc = 0; sc < 5 && c < 0; sc++)
                for (int w = 0; w < nw; w++) if (bucket[sc][w]) { c = w * 64 + __builtin_ctzll(bucket[sc][w]); break; }
            if (c < 0) { dead = 1; continue; }
            bclr(scr[c], c); setb(&cur.F[i], c); cur.cnt[i]++;
            member_insert(i, c); clen[m] = i; cval[m] = c; m++;
            int x[4] = { c << 1, (c << 1) | 1, c, c | hi };
            for (int a = 0; a < 4; a++) {
                if (getb(&cur.F[L], x[a])) continue;
                setb(&cur.F[L], x[a]); cur.cnt[L]++;
                int p = x[a] >> 1, q = x[a] & mask;
                if (!getb(&cur.F[i], p)) { bclr(scr[p], p); scr[p]--; bset(scr[p], p); }
                if (q != p && !getb(&cur.F[i], q)) { bclr(scr[q], q); scr[q]--; bset(scr[q], q); }
            }
        }
    }
    for (int t = n; t < m; t++) member[clen[t]][cval[t]] = 0;
}
static void dfs(int i, state *s, int budget, int n, int dead) {
    if (i == SPLITD) { if ((splitctr++) % P != ID) return; }
    if (i == L - 1 && FAST) { leaf_level(s, budget, n, dead); return; }
    if (i == L) {
        if (budget < 1) return;
        nprof++; prof[L] = budget;
        if (dead) { report_fail(); return; }
        int avail = (1 << L) - s->cnt[L];
        if (avail >= budget) { nok++; if ((nprof & 8191) == 1) sample_check(n, budget); }
        else report_fail();
        return;
    }
    int unit = 1 << (L - i);
    state cur = *s; int m = n;
    for (int k = 0; ; k++) {
        prof[i] = k;
        dfs(i + 1, &cur, budget - k * unit, m, dead);
        if ((k + 1) * unit > budget - 1) break;
        if (!dead) {
            int c = pick(&cur, i);
            if (c < 0) dead = 1;
            else { add_word(&cur, i, c); member_insert(i, c); clen[m] = i; cval[m] = c; m++; }
        }
    }
    for (int t = n; t < m; t++) member[clen[t]][cval[t]] = 0;   /* undo membership of words added at this level */
}
int main(int argc, char **argv) {
    L = argc > 1 ? atoi(argv[1]) : 10;
    if (argc > 3) { P = atoi(argv[2]); ID = atoi(argv[3]); }
    if (argc > 4) FAST = atoi(argv[4]);
    if (argc > 5) SPLITD = atoi(argv[5]);
    if (SPLITD >= L - 1) SPLITD = L - 2;
    state s; memset(&s, 0, sizeof s);
    dfs(1, &s, 3 << (L - 2), 0, 0);
    printf("SUMMARY L=%d part %d/%d: profiles=%ld greedy-verified=%ld failed=%ld sampled-rechecks=%ld\n", L, ID, P, nprof, nok, nfail, nsample);
    return 0;
}
