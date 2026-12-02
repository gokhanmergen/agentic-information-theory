// Heuristic search for a (non-circulant) Haemers fitting matrix of G = C5^{v3} over F_p of rank <= r.
// Equivalent vector form: M = A B^T fits G iff for every x, b_x is NOT in W_x = span{b_y : y - x in D},
// D = {0,+-2}^3 \ 0 (the non-neighbours of x in G); then a_x can be chosen in W_x^perp with <a_x,b_x> != 0.
// Simulated annealing on cost = #{x : b_x in W_x}.  Moves: resample b_v (uniform random, or for a bad v
// with dim W_v < r a random vector outside W_v).  Cost 0 => print and self-verify the representation.
// Usage: ./haemers_sa p r seed seconds
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <ctime>
#include <cmath>
using namespace std;
static int P, R;
static int nb[125][26];
static int B[125][16];
static int inv[16];
// rank of rows (n x R) mod P, optionally test whether extra vector is in span: returns (rank, inSpan)
static void span_test(int x, int* extra, int& rk, int& insp) {
    int m[27][16];
    int n = 0;
    for (int k = 0; k < 26; ++k) { memcpy(m[n], B[nb[x][k]], sizeof(int) * R); ++n; }
    rk = 0;
    int pivcol[16];
    for (int c = 0; c < R && rk < n; ++c) {
        int piv = -1;
        for (int i = rk; i < n; ++i) if (m[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != rk) for (int j = 0; j < R; ++j) swap(m[piv][j], m[rk][j]);
        int iv = inv[m[rk][c]];
        for (int j = 0; j < R; ++j) m[rk][j] = m[rk][j] * iv % P;
        for (int i = 0; i < n; ++i) if (i != rk && m[i][c]) {
            int f = m[i][c];
            for (int j = 0; j < R; ++j) m[i][j] = ((m[i][j] - f * m[rk][j]) % P + P) % P;
        }
        pivcol[rk] = c; ++rk;
    }
    if (!extra) { insp = 0; return; }
    int v[16]; memcpy(v, extra, sizeof(int) * R);
    for (int i = 0; i < rk; ++i) { int c = pivcol[i]; int f = v[c]; if (f) for (int j = 0; j < R; ++j) v[j] = ((v[j] - f * m[i][j]) % P + P) % P; }
    insp = 1; for (int j = 0; j < R; ++j) if (v[j]) { insp = 0; break; }
}
static int bad(int x) { int rk, in; span_test(x, B[x], rk, in); return in; }
int main(int argc, char** argv) {
    P = atoi(argv[1]); R = atoi(argv[2]); unsigned seed = atoi(argv[3]); double secs = atof(argv[4]);
    for (int a = 1; a < P; ++a) for (int b = 1; b < P; ++b) if (a * b % P == 1) inv[a] = b;
    int D[26][3], nd = 0;
    int vals[3] = {0, 2, 3};
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) for (int k = 0; k < 3; ++k) if (i || j || k) { D[nd][0] = vals[i]; D[nd][1] = vals[j]; D[nd][2] = vals[k]; ++nd; }
    for (int x = 0; x < 125; ++x) { int x0 = x % 5, x1 = (x / 5) % 5, x2 = x / 25;
        for (int k = 0; k < 26; ++k) nb[x][k] = (x0 + D[k][0]) % 5 + 5 * ((x1 + D[k][1]) % 5) + 25 * ((x2 + D[k][2]) % 5); }
    mt19937 rng(seed);
    for (int x = 0; x < 125; ++x) for (int j = 0; j < R; ++j) B[x][j] = rng() % P;
    vector<int> isbad(125);
    int cost = 0;
    for (int x = 0; x < 125; ++x) { isbad[x] = bad(x); cost += isbad[x]; }
    int best = cost;
    clock_t t0 = clock();
    long long it = 0;
    double T = 2.0;
    while (cost > 0 && (double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        ++it;
        if (it % 20000 == 0) { T *= 0.97; if (T < 0.05) T = 1.5; }
        int v = rng() % 125;
        if (rng() % 2) { // focus on bad vertex or neighbour of a bad vertex
            int x; do { x = rng() % 125; } while (!isbad[x]);
            v = (rng() % 3 == 0) ? x : nb[x][rng() % 26];
        }
        int old[16]; memcpy(old, B[v], sizeof(int) * R);
        // propose
        for (int tries = 0; tries < 20; ++tries) {
            for (int j = 0; j < R; ++j) B[v][j] = rng() % P;
            int rk, in; span_test(v, B[v], rk, in);
            if (!in) break;
        }
        int nc = cost;
        vector<pair<int,int>> ch;
        int nbv = bad(v); if (nbv != isbad[v]) { nc += nbv - isbad[v]; ch.push_back({v, nbv}); }
        for (int k = 0; k < 26; ++k) { int y = nb[v][k]; int by = bad(y); if (by != isbad[y]) { nc += by - isbad[y]; ch.push_back({y, by}); } }
        if (nc <= cost || exp((cost - nc) / T) > (rng() % 1000000) / 1e6) {
            cost = nc; for (auto& c : ch) isbad[c.first] = c.second;
            if (cost < best) { best = cost; printf("it %lld cost %d T %.2f\n", it, cost, T); fflush(stdout); }
        } else memcpy(B[v], old, sizeof(int) * R);
    }
    printf("p=%d r=%d seed=%u: final cost %d, best %d, iterations %lld\n", P, R, seed, cost, best, it);
    if (cost == 0) {
        int okall = 1; for (int x = 0; x < 125; ++x) if (bad(x)) okall = 0;
        printf("FOUND representation, self-check %s\n", okall ? "PASSED" : "FAILED");
        for (int x = 0; x < 125; ++x) { for (int j = 0; j < R; ++j) printf("%d", B[x][j]); printf("\n"); }
    }
}
