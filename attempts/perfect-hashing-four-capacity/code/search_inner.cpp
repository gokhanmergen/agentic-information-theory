#include <iostream>
#include <vector>
#include <cmath>
#include <random>
#include <algorithm>
#include <iomanip>
#include <cstdint>
#include <cstring>

using namespace std;

// Fast incremental optimizer for inner codes C in {0,1,2,3}^ell of size Q
// maximizing S(C) = number of separated 4-subsets, and thus
// R(C) = (1 / (3 * ell)) * log2(1 / (1 - 24 * S(C) / Q^4)).

struct InnerCodeOptimizer {
    int Q, ell;
    vector<vector<int>> C; // C[r][j] in {0,1,2,3}
    vector<vector<vector<int>>> bucket; // bucket[j][v] = list of rows r with C[r][j] = v
    // Compact index for 4-subsets (a < b < c < d)
    vector<int> comb4_idx; // flat lookup or direct table
    vector<uint8_t> sep_cnt;
    int total_sep;
    int n_quads;

    // Precompute binomial coefficients for combinatorial number system
    int binom[65][5];

    inline int quad_id(int a, int b, int c, int d) const {
        // Sort 4 ints (fast sorting network)
        if (a > b) swap(a, b);
        if (c > d) swap(c, d);
        if (a > c) swap(a, c);
        if (b > d) swap(b, d);
        if (b > c) swap(b, c);
        return binom[d][4] + binom[c][3] + binom[b][2] + a;
    }

    InnerCodeOptimizer(int Q_, int ell_) : Q(Q_), ell(ell_) {
        memset(binom, 0, sizeof(binom));
        for (int n = 0; n <= 64; ++n) {
            binom[n][0] = 1;
            for (int k = 1; k <= 4 && k <= n; ++k) {
                binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
            }
        }
        n_quads = binom[Q][4];
        sep_cnt.assign(n_quads, 0);
        C.assign(Q, vector<int>(ell, 0));
        bucket.assign(ell, vector<vector<int>>(4));
        total_sep = 0;
    }

    void rebuild() {
        fill(sep_cnt.begin(), sep_cnt.end(), 0);
        total_sep = 0;
        for (int j = 0; j < ell; ++j) {
            for (int v = 0; v < 4; ++v) bucket[j][v].clear();
            for (int r = 0; r < Q; ++r) bucket[j][C[r][j]].push_back(r);
            const auto &b0 = bucket[j][0];
            const auto &b1 = bucket[j][1];
            const auto &b2 = bucket[j][2];
            const auto &b3 = bucket[j][3];
            for (int r0 : b0)
                for (int r1 : b1)
                    for (int r2 : b2)
                        for (int r3 : b3) {
                            int id = quad_id(r0, r1, r2, r3);
                            if (sep_cnt[id] == 0) total_sep++;
                            sep_cnt[id]++;
                        }
        }
    }

    // Compute delta in total_sep if C[r][j] changes from old_v to new_v (without modifying state)
    int eval_delta(int r, int j, int new_v) const {
        int old_v = C[r][j];
        if (old_v == new_v) return 0;
        int delta = 0;
        // Quads that lose separation at col j: {r} U {1 from each v != old_v}
        int o[3], oi = 0;
        for (int v = 0; v < 4; ++v) if (v != old_v) o[oi++] = v;
        for (int a : bucket[j][o[0]])
            for (int b : bucket[j][o[1]])
                for (int c : bucket[j][o[2]]) {
                    int id = quad_id(r, a, b, c);
                    if (sep_cnt[id] == 1) delta--;
                }
        // Quads that gain separation at col j: {r} U {1 from each v != new_v}
        // Note: in bucket[j][old_v], r itself is currently present and must be skipped!
        int n3[3], ni = 0;
        for (int v = 0; v < 4; ++v) if (v != new_v) n3[ni++] = v;
        for (int a : bucket[j][n3[0]]) {
            if (a == r) continue;
            for (int b : bucket[j][n3[1]]) {
                if (b == r) continue;
                for (int c : bucket[j][n3[2]]) {
                    if (c == r) continue;
                    int id = quad_id(r, a, b, c);
                    if (sep_cnt[id] == 0) delta++;
                }
            }
        }
        return delta;
    }

    void apply_move(int r, int j, int new_v) {
        int old_v = C[r][j];
        if (old_v == new_v) return;
        // Decrement old
        int o[3], oi = 0;
        for (int v = 0; v < 4; ++v) if (v != old_v) o[oi++] = v;
        for (int a : bucket[j][o[0]])
            for (int b : bucket[j][o[1]])
                for (int c : bucket[j][o[2]]) {
                    int id = quad_id(r, a, b, c);
                    sep_cnt[id]--;
                    if (sep_cnt[id] == 0) total_sep--;
                }
        // Update bucket
        auto &bo = bucket[j][old_v];
        for (size_t i = 0; i < bo.size(); ++i) {
            if (bo[i] == r) { bo[i] = bo.back(); bo.pop_back(); break; }
        }
        C[r][j] = new_v;
        bucket[j][new_v].push_back(r);
        // Increment new
        int n3[3], ni = 0;
        for (int v = 0; v < 4; ++v) if (v != new_v) n3[ni++] = v;
        for (int a : bucket[j][n3[0]])
            for (int b : bucket[j][n3[1]])
                for (int c : bucket[j][n3[2]]) {
                    int id = quad_id(r, a, b, c);
                    if (sep_cnt[id] == 0) total_sep++;
                    sep_cnt[id]++;
                }
    }

    double rate(int sep) const {
        double q4 = (double)Q * Q * Q * Q;
        double p = 24.0 * sep / q4;
        return -log2(1.0 - p) / (3.0 * ell);
    }

    void run_sa(int steps, uint64_t seed, bool init_balanced = true) {
        mt19937_64 rng(seed);
        if (init_balanced) {
            for (int j = 0; j < ell; ++j) {
                vector<int> perm(Q);
                for (int r = 0; r < Q; ++r) perm[r] = r % 4;
                shuffle(perm.begin(), perm.end(), rng);
                for (int r = 0; r < Q; ++r) C[r][j] = perm[r];
            }
        }
        rebuild();
        int best_sep = total_sep;
        auto best_C = C;

        double T0 = max(1.0, (double)n_quads * 0.002);
        double T1 = 0.05;
        uniform_real_distribution<double> U(0.0, 1.0);

        for (int step = 0; step < steps; ++step) {
            double frac = (double)step / steps;
            double T = T0 * pow(T1 / T0, frac);
            int r = rng() % Q;
            int j = rng() % ell;
            int new_v = (C[r][j] + 1 + (rng() % 3)) & 3;
            int d = eval_delta(r, j, new_v);
            if (d >= 0 || U(rng) < exp((double)d / T)) {
                apply_move(r, j, new_v);
                if (total_sep > best_sep) {
                    best_sep = total_sep;
                    best_C = C;
                }
            }
        }
        // Greedy polish
        C = best_C;
        rebuild();
        bool improved = true;
        while (improved) {
            improved = false;
            for (int r = 0; r < Q; ++r) {
                for (int j = 0; j < ell; ++j) {
                    int best_v = C[r][j], best_d = 0;
                    for (int v = 0; v < 4; ++v) {
                        if (v == C[r][j]) continue;
                        int d = eval_delta(r, j, v);
                        if (d > best_d) { best_d = d; best_v = v; }
                    }
                    if (best_d > 0) {
                        apply_move(r, j, best_v);
                        improved = true;
                    }
                }
            }
        }
    }
};

int main() {
    cout << fixed << setprecision(10);
    double XY_RECORD = -log2(1.0 - 24.0 * 1100.0 / (16.0*16.0*16.0*16.0)) / 15.0;
    cout << "Xing-Yuan [5,2] MDS record: " << XY_RECORD << "\n\n";

    // Sweep (ell, Q) pairs!
    vector<pair<int, int>> configs = {
        {4, 12}, {4, 16}, {4, 20},
        {5, 12}, {5, 15}, {5, 16}, {5, 17}, {5, 18}, {5, 20}, {5, 24},
        {6, 16}, {6, 18}, {6, 20}, {6, 24}, {6, 28},
        {7, 16}, {7, 20}, {7, 24}, {7, 28},
        {8, 16}, {8, 20}, {8, 24},
        {9, 16}, {9, 20}, {9, 24},
        {10, 16}, {10, 20}
    };

    double global_best_rate = 0.0;
    for (auto [ell, Q] : configs) {
        int best_sep = 0;
        vector<vector<int>> best_C;
        int trials = (Q <= 20) ? 10 : 4;
        int steps = (Q <= 16) ? 150000 : (Q <= 20 ? 80000 : 30000);
        for (int t = 0; t < trials; ++t) {
            InnerCodeOptimizer opt(Q, ell);
            opt.run_sa(steps, 1000 * ell + 100 * Q + t);
            if (opt.total_sep > best_sep) {
                best_sep = opt.total_sep;
                best_C = opt.C;
            }
        }
        InnerCodeOptimizer chk(Q, ell);
        chk.C = best_C;
        chk.rebuild();
        double r = chk.rate(chk.total_sep);
        string marker = (r > XY_RECORD + 1e-12) ? "  <--- BEATS XING-YUAN!!" : "";
        cout << "ell=" << setw(2) << ell << " Q=" << setw(2) << Q
             << " sep=" << setw(6) << chk.total_sep << "/" << setw(6) << chk.n_quads
             << " frac=" << setprecision(6) << (double)chk.total_sep / chk.n_quads
             << " rate=" << setprecision(10) << r << marker << "\n";
        cout.flush();
        if (r > global_best_rate) {
            global_best_rate = r;
            if (r > XY_RECORD + 1e-12) {
                cout << "  BEST CODE MATRIX (" << Q << "x" << ell << "):\n";
                for (int i = 0; i < Q; ++i) {
                    cout << "    ";
                    for (int j = 0; j < ell; ++j) cout << best_C[i][j];
                    cout << "\n";
                }
            }
        }
    }
    return 0;
}
