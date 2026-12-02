// k-fixed tabu search for an independent set of size k in (C5^{v3})^{(x)k}, k = 2 or 3 (BLOCK).
// Vertex = BLOCK halves, each half in Z_5^3 encoded 0..124 (digits base 5).
// Distinct u, v are NON-adjacent (compatible) iff for some half h: u_h != v_h and u_h - v_h in
// D = {0,+-2}^3 \ {0}.  We search S, |S| = K, minimising #incompatible pairs; 0 = independent set.
// Usage: ./tabu_alpha BLOCK K seed maxiters [restarts]
// Prints any found independent set (vertex codes) and verifies it by brute force before printing.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <algorithm>
using namespace std;
static bool C3[125][125];
static int BLOCK, N;
static vector<int> half[3];
static inline bool compat(int u, int v) {
    for (int h = 0; h < BLOCK; ++h)
        if (C3[half[h][u]][half[h][v]]) return true;
    return false;
}
int main(int argc, char** argv) {
    BLOCK = atoi(argv[1]);
    int K = atoi(argv[2]);
    unsigned seed = atoi(argv[3]);
    long long maxit = atoll(argv[4]);
    int restarts = argc > 5 ? atoi(argv[5]) : 1;
    N = 1;
    for (int h = 0; h < BLOCK; ++h) N *= 125;
    for (int a = 0; a < 125; ++a)
        for (int b = 0; b < 125; ++b) {
            int ok = (a != b);
            int aa = a, bb = b;
            for (int i = 0; i < 3; ++i) {
                int d = ((aa % 5) - (bb % 5) + 5) % 5;
                if (d == 1 || d == 4) ok = 0;
                aa /= 5; bb /= 5;
            }
            C3[a][b] = ok;
        }
    for (int h = 0; h < BLOCK; ++h) {
        half[h].resize(N);
        for (int v = 0; v < N; ++v) {
            int t = v;
            for (int g = 0; g < h; ++g) t /= 125;
            half[h][v] = t % 125;
        }
    }
    mt19937_64 rng(seed);
    vector<int> c(N), inS(N), tabu(N);
    for (int r = 0; r < restarts; ++r) {
        vector<int> S;
        fill(inS.begin(), inS.end(), 0);
        fill(tabu.begin(), tabu.end(), 0);
        fill(c.begin(), c.end(), 0);
        // greedy random start: vertex 0 forced (vertex-transitivity), then random low-conflict
        vector<int> order(N);
        for (int i = 0; i < N; ++i) order[i] = i;
        shuffle(order.begin() + 1, order.end(), rng);
        auto add = [&](int v) {
            S.push_back(v); inS[v] = 1;
            for (int w = 0; w < N; ++w) if (w != v && !compat(v, w)) c[w]++;
        };
        auto rem = [&](int v) {
            S.erase(find(S.begin(), S.end(), v)); inS[v] = 0;
            for (int w = 0; w < N; ++w) if (w != v && !compat(v, w)) c[w]--;
        };
        add(0);
        for (int i = 1; i < N && (int)S.size() < K; ++i) if (c[order[i]] == 0) add(order[i]);
        while ((int)S.size() < K) {
            int best = -1;
            for (int i = 1; i < N; ++i) { int v = order[i]; if (!inS[v] && (best < 0 || c[v] < c[best])) best = v; }
            add(best);
        }
        long long f = 0;
        for (int v : S) f += c[v];
        f /= 2;
        long long bestf = f;
        long long it;
        for (it = 1; it <= maxit && f > 0; ++it) {
            // pick u in S with max c (non-tabu), v not in S with min c (non-tabu); random ties
            int bu = -1, cntu = 0;
            for (int v : S) {
                if (v == 0 && BLOCK == 2) {}  // allow moving 0 too
                if (tabu[v] > it) continue;
                if (bu < 0 || c[v] > c[bu]) { bu = v; cntu = 1; }
                else if (c[v] == c[bu] && (rng() % (++cntu)) == 0) bu = v;
            }
            if (bu < 0) bu = S[rng() % S.size()];
            int bv = -1, cntv = 0;
            for (int w = 0; w < N; ++w) {
                if (inS[w] || tabu[w] > it) continue;
                int cw = c[w] - (!compat(w, bu) ? 1 : 0);
                if (bv < 0) { bv = w; cntv = 1; continue; }
                int cb = c[bv] - (!compat(bv, bu) ? 1 : 0);
                if (cw < cb) { bv = w; cntv = 1; }
                else if (cw == cb && (rng() % (++cntv)) == 0) bv = w;
            }
            int du = c[bu];
            int dv = c[bv] - (!compat(bv, bu) ? 1 : 0);
            rem(bu);
            add(bv);
            f += dv - du;
            tabu[bu] = it + 7 + rng() % 10;
            tabu[bv] = it + 3 + rng() % 5;
            if (f < bestf) bestf = f;
        }
        printf("restart %d: K=%d final f=%lld best f=%lld iters=%lld\n", r, K, f, bestf, it - 1);
        fflush(stdout);
        if (f == 0) {
            // brute-force verification
            for (size_t i = 0; i < S.size(); ++i)
                for (size_t j = i + 1; j < S.size(); ++j)
                    if (!compat(S[i], S[j])) { printf("VERIFY FAIL\n"); return 1; }
            sort(S.begin(), S.end());
            printf("FOUND independent set of size %zu (verified):", S.size());
            for (int v : S) printf(" %d", v);
            printf("\n");
            fflush(stdout);
            return 0;
        }
    }
    return 0;
}
