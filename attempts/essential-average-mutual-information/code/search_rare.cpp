#include <iostream>
#include <vector>
#include <cmath>
#include <random>
#include <algorithm>
#include <iomanip>
#include <numeric>

using namespace std;

void gen_partitions(int N, int K, int idx, int used, vector<int>& cur, vector<vector<int>>& out) {
    if (idx == N) {
        if (used == K) out.push_back(cur);
        return;
    }
    int rem = N - idx;
    if (rem > K - used) {
        for (int b = 0; b < used; ++b) {
            cur[idx] = b;
            gen_partitions(N, K, idx + 1, used, cur, out);
        }
    }
    if (used < K) {
        cur[idx] = used;
        gen_partitions(N, K, idx + 1, used + 1, cur, out);
    }
}

inline double kl_vec(const vector<double>& p, const vector<double>& w) {
    double s = 0.0;
    for (size_t i = 0; i < p.size(); ++i) {
        if (p[i] > 1e-300) s += p[i] * log(p[i] / w[i]);
    }
    return s;
}

// Test 1-bomb rare-event limit for (N, M):
// 1 bomb row + (N-1) heavy rows, (M-1) rare columns!
// Ratio = rho_M / (1 + rho_M - rho_{M-1})
// Also test 0-bomb rare-event limit for (N, M):
// N heavy rows, (M-1) rare columns -> ratio = rho_M(N rows, M-1 rare cols)
struct RareEval {
    int R; // number of heavy rows
    int C; // number of rare cols (= M - 1)
    int M; // target cells (= C + 1)
    bool has_bomb;
    vector<vector<int>> partsM;
    vector<vector<int>> partsM1;

    RareEval(int N, int M_, bool bomb) : R(bomb ? N - 1 : N), C(M_ - 1), M(M_), has_bomb(bomb) {
        vector<int> cur(R, 0);
        gen_partitions(R, M, 0, 0, cur, partsM);
        if (bomb) gen_partitions(R, M - 1, 0, 0, cur, partsM1);
    }

    double eval(const vector<double>& z) const {
        // z layout: w[R], u[C][R], U[C] (all in log-space, with mask handled outside)
        vector<double> w(R);
        double sw = 0.0;
        for (int r = 0; r < R; ++r) { w[r] = z[r]; sw += w[r]; }
        if (sw <= 1e-300) return 2.0;
        for (int r = 0; r < R; ++r) w[r] /= sw;
        for (int r = 0; r < R; ++r) if (w[r] < 1e-15) return 2.0;

        vector<vector<double>> u(C, vector<double>(R));
        vector<double> U(C);
        for (int c = 0; c < C; ++c) {
            double su = 0.0;
            for (int r = 0; r < R; ++r) { u[c][r] = z[R + c * R + r]; su += u[c][r]; }
            if (su <= 1e-300) return 2.0;
            for (int r = 0; r < R; ++r) u[c][r] /= su;
            U[c] = z[R + C * R + c];
        }
        double J = 0.0;
        for (int c = 0; c < C; ++c) J += U[c] * kl_vec(u[c], w);
        if (J <= 1e-12) return 2.0;

        auto best_k = [&](const vector<vector<int>>& parts, int K) -> double {
            double best = 0.0;
            vector<double> wm(K), um(K);
            for (const auto& pt : parts) {
                fill(wm.begin(), wm.end(), 0.0);
                for (int r = 0; r < R; ++r) wm[pt[r]] += w[r];
                double val = 0.0;
                for (int c = 0; c < C; ++c) {
                    fill(um.begin(), um.end(), 0.0);
                    for (int r = 0; r < R; ++r) um[pt[r]] += u[c][r];
                    val += U[c] * kl_vec(um, wm);
                }
                if (val > best) best = val;
            }
            return best / J;
        };

        double rM = best_k(partsM, M);
        if (!has_bomb) return rM;
        double rM1 = best_k(partsM1, M - 1);
        return rM / (1.0 + rM - rM1);
    }
};

void search_rare(int N, int M, bool bomb, int restarts, uint64_t seed) {
    RareEval ev(N, M, bomb);
    int dim = ev.R + ev.C * ev.R + ev.C;
    double target = (double)(M - 1) / (double)(N - 1);
    mt19937_64 rng(seed);
    normal_distribution<double> nd(0.0, 1.0);
    uniform_real_distribution<double> u01(0.0, 1.0);

    double best_val = 2.0;
    vector<double> best_x(dim);

    for (int t = 0; t < restarts; ++t) {
        vector<double> x(dim, 0.0);
        vector<int> active;
        for (int r = 0; r < ev.R; ++r) { x[r] = exp(1.5 * nd(rng)); active.push_back(r); }
        for (int c = 0; c < ev.C; ++c) {
            int g = rng() % ev.R;
            for (int r = 0; r < ev.R; ++r) {
                int idx = ev.R + c * ev.R + r;
                if (r == g || u01(rng) > 0.35) {
                    x[idx] = exp(2.0 * nd(rng));
                    active.push_back(idx);
                }
            }
            int uidx = ev.R + ev.C * ev.R + c;
            x[uidx] = exp(1.0 * nd(rng));
            active.push_back(uidx);
        }

        // Coordinate + random search directly on x
        double cur = ev.eval(x);
        double step = 0.3;
        for (int iter = 0; iter < 150; ++iter) {
            bool imp = false;
            for (int idx : active) {
                double old = x[idx];
                double cands[3] = {old * (1.0 + step), old * max(0.0, 1.0 - step), (idx >= ev.R && idx < ev.R + ev.C * ev.R) ? 0.0 : old};
                double bv = cur, bp = old;
                for (double c : cands) {
                    if (c == old) continue;
                    x[idx] = c;
                    double v = ev.eval(x);
                    if (v < bv - 1e-12) { bv = v; bp = c; imp = true; }
                }
                x[idx] = bp; cur = bv;
            }
            for (int k = 0; k < 15; ++k) {
                vector<double> x2 = x;
                for (int idx : active) if (x[idx] > 0) x2[idx] *= exp(step * 0.4 * nd(rng));
                double v = ev.eval(x2);
                if (v < cur - 1e-12) { x = x2; cur = v; imp = true; }
            }
            if (!imp) step *= 0.55;
            if (step < 1e-8) break;
        }
        if (cur < best_val) { best_val = cur; best_x = x; }
    }
    cout << "(N=" << N << ", M=" << M << ") bomb=" << bomb
         << "  best=" << fixed << setprecision(10) << best_val
         << "  target=" << target
         << "  diff=" << scientific << setprecision(4) << (best_val - target)
         << (best_val < target - 1e-6 ? "  *** BEATS! ***" : "") << endl;
}

int main() {
    search_rare(4, 3, true,  200, 1);
    search_rare(5, 3, false, 200, 2);
    search_rare(5, 3, true,  300, 3);
    search_rare(5, 4, true,  200, 4);
    search_rare(6, 4, false, 150, 5);
    search_rare(6, 4, true,  200, 6);
    search_rare(6, 5, true,  150, 7);
    return 0;
}
