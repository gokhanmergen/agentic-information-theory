#include <iostream>
#include <vector>
#include <cmath>
#include <random>
#include <algorithm>
#include <iomanip>
#include <numeric>

using namespace std;

void gen_partitions(int N, int M, int idx, int used, vector<int>& cur, vector<vector<int>>& out) {
    if (idx == N) {
        if (used == M) out.push_back(cur);
        return;
    }
    int rem = N - idx;
    if (rem > M - used) {
        for (int b = 0; b < used; ++b) {
            cur[idx] = b;
            gen_partitions(N, M, idx + 1, used, cur, out);
        }
    }
    if (used < M) {
        cur[idx] = used;
        gen_partitions(N, M, idx + 1, used + 1, cur, out);
    }
}

inline long double xlogx(long double x) {
    return (x > 1e-300L) ? x * logl(x) : 0.0L;
}

// Compute exact I(S; C) directly via KL sum to avoid catastrophic cancellation when I is small!
// Wait: I(S; C) = sum_{s,c} p_{s,c} log(p_{s,c} / (p_s * p_c))
// Better yet: sum_{s,c} (p_{s,c} log(p_{s,c} / (p_s p_c)) - p_{s,c} + p_s p_c)
// Each term is >= 0! ZERO CANCELLATION!
inline long double kl_term(long double p, long double q) {
    if (p <= 0.0L) return q;
    if (q <= 0.0L) return 1e100L;
    long double r = p / q;
    if (fabsl(r - 1.0L) < 1e-4L) {
        // p * log(1 + d) - p + q = q * ((1+d)*log(1+d) - d)
        long double d = (p - q) / q;
        return q * (0.5L * d * d - (1.0L / 6.0L) * d * d * d + (1.0L / 12.0L) * d * d * d * d
                    - (1.0L / 20.0L) * d * d * d * d * d);
    }
    return p * logl(r) - p + q;
}

struct Evaluator {
    int N, M;
    double min_I;
    vector<vector<int>> parts;

    Evaluator(int n, int m, double minI = 1e-12) : N(n), M(m), min_I(minI) {
        vector<int> cur(N, 0);
        gen_partitions(N, M, 0, 0, cur, parts);
    }

    long double mi_exact(const long double* P, int rows) const {
        long double ps[16] = {0.0L}, pc[16] = {0.0L};
        for (int s = 0; s < rows; ++s)
            for (int c = 0; c < M; ++c) {
                long double v = P[s * M + c];
                ps[s] += v;
                pc[c] += v;
            }
        long double ans = 0.0L;
        for (int s = 0; s < rows; ++s)
            for (int c = 0; c < M; ++c)
                ans += kl_term(P[s * M + c], ps[s] * pc[c]);
        return ans;
    }

    double eval(const vector<double>& P, double* out_I = nullptr) const {
        long double sum_all = 0.0L;
        for (double v : P) sum_all += (long double)v;
        if (sum_all <= 1e-300L) return 2.0;
        long double inv_sum = 1.0L / sum_all;
        long double Pn[16 * 16];
        for (int i = 0; i < N * M; ++i) Pn[i] = (long double)P[i] * inv_sum;

        long double I_SC = mi_exact(Pn, N);
        if (out_I) *out_I = (double)I_SC;
        if (I_SC <= (long double)min_I) return 2.0;

        long double best_I = -1.0L;
        long double B[16 * 16];
        for (const auto& p : parts) {
            for (int i = 0; i < M * M; ++i) B[i] = 0.0L;
            for (int s = 0; s < N; ++s) {
                int b = p[s];
                for (int c = 0; c < M; ++c) B[b * M + c] += Pn[s * M + c];
            }
            long double If = mi_exact(B, M);
            if (If > best_I) best_I = If;
        }
        return (double)(best_I / I_SC);
    }
};

double optimize_nm(const Evaluator& ev, vector<double>& x, const vector<int>& active_idx, int max_iter, double step_scale, mt19937_64& rng) {
    int d = (int)active_idx.size();
    if (d <= 1) return ev.eval(x);

    auto eval_z = [&](const vector<double>& z) -> double {
        vector<double> P(ev.N * ev.M, 0.0);
        double maxz = *max_element(z.begin(), z.end());
        for (int i = 0; i < d; ++i) {
            double v = z[i] - maxz;
            P[active_idx[i]] = (v < -700.0) ? 0.0 : exp(v);
        }
        return ev.eval(P);
    };

    vector<double> z0(d);
    for (int i = 0; i < d; ++i) z0[i] = log(max(x[active_idx[i]], 1e-30));

    vector<vector<double>> simp(d + 1, z0);
    vector<double> fval(d + 1);
    fval[0] = eval_z(simp[0]);
    uniform_real_distribution<double> u01(-1.0, 1.0);
    for (int i = 1; i <= d; ++i) {
        simp[i][i - 1] += step_scale * (0.5 + 0.5 * fabs(u01(rng)));
        fval[i] = eval_z(simp[i]);
    }

    vector<int> order(d + 1);
    iota(order.begin(), order.end(), 0);
    vector<double> centroid(d), xr(d), xe(d), xc(d);

    for (int it = 0; it < max_iter; ++it) {
        sort(order.begin(), order.end(), [&](int a, int b) { return fval[a] < fval[b]; });
        int best = order[0], worst = order[d], second_worst = order[d - 1];
        if (fval[worst] - fval[best] < 1e-13 && it > 200) break;

        fill(centroid.begin(), centroid.end(), 0.0);
        for (int i = 0; i < d; ++i)
            for (int j = 0; j < d; ++j) centroid[j] += simp[order[i]][j];
        for (int j = 0; j < d; ++j) centroid[j] /= d;

        for (int j = 0; j < d; ++j) xr[j] = centroid[j] + (centroid[j] - simp[worst][j]);
        double fr = eval_z(xr);
        if (fr < fval[second_worst] && fr >= fval[best]) {
            simp[worst] = xr; fval[worst] = fr;
        } else if (fr < fval[best]) {
            for (int j = 0; j < d; ++j) xe[j] = centroid[j] + 2.0 * (xr[j] - centroid[j]);
            double fe = eval_z(xe);
            if (fe < fr) { simp[worst] = xe; fval[worst] = fe; }
            else { simp[worst] = xr; fval[worst] = fr; }
        } else {
            bool outside = (fr < fval[worst]);
            for (int j = 0; j < d; ++j)
                xc[j] = centroid[j] + (outside ? 0.5 * (xr[j] - centroid[j]) : -0.5 * (centroid[j] - simp[worst][j]));
            double fc = eval_z(xc);
            if (fc < (outside ? fr : fval[worst])) {
                simp[worst] = xc; fval[worst] = fc;
            } else {
                for (int i = 1; i <= d; ++i) {
                    int idx = order[i];
                    for (int j = 0; j < d; ++j)
                        simp[idx][j] = simp[best][j] + 0.5 * (simp[idx][j] - simp[best][j]);
                    fval[idx] = eval_z(simp[idx]);
                }
            }
        }
    }
    sort(order.begin(), order.end(), [&](int a, int b) { return fval[a] < fval[b]; });
    const auto& zb = simp[order[0]];
    double maxz = *max_element(zb.begin(), zb.end());
    fill(x.begin(), x.end(), 0.0);
    double s = 0.0;
    for (int i = 0; i < d; ++i) {
        double v = zb[i] - maxz;
        x[active_idx[i]] = (v < -700.0) ? 0.0 : exp(v);
        s += x[active_idx[i]];
    }
    for (double& v : x) v /= s;
    return fval[order[0]];
}

double optimize_direct(const Evaluator& ev, vector<double>& P, int rounds, mt19937_64& rng) {
    int NM = ev.N * ev.M;
    double cur = ev.eval(P);
    double step = 0.25;
    for (int r = 0; r < rounds; ++r) {
        bool improved = false;
        for (int i = 0; i < NM; ++i) {
            double old = P[i];
            double cands[5] = {old * (1.0 + step), old * max(0.0, 1.0 - step), old + step * 0.05, max(0.0, old - step * 0.05), 0.0};
            double best_v = cur, best_p = old;
            for (double c : cands) {
                if (c == old) continue;
                P[i] = c;
                double val = ev.eval(P);
                if (val < best_v - 1e-14) { best_v = val; best_p = c; improved = true; }
            }
            P[i] = best_p; cur = best_v;
        }
        normal_distribution<double> nd(0.0, 1.0);
        for (int t = 0; t < 25; ++t) {
            vector<double> P2 = P;
            for (int i = 0; i < NM; ++i) {
                if (P[i] > 0) P2[i] = max(0.0, P[i] * exp(step * 0.3 * nd(rng)));
                else if (nd(rng) > 1.8) P2[i] = step * 1e-4;
            }
            double val = ev.eval(P2);
            if (val < cur - 1e-14) { P = P2; cur = val; improved = true; }
        }
        if (!improved) step *= 0.5;
        if (step < 1e-12) break;
    }
    double s = accumulate(P.begin(), P.end(), 0.0);
    if (s > 0) for (double& v : P) v /= s;
    return cur;
}

void run_case(int N, int M, double min_I, int restarts, uint64_t seed) {
    Evaluator ev(N, M, min_I);
    double target = (double)(M - 1) / (double)(N - 1);
    cout << "=== (N=" << N << ", M=" << M << ") min_I=" << min_I << " target=" << fixed << setprecision(10) << target << " ===" << endl;
    mt19937_64 rng(seed);
    uniform_real_distribution<double> u01(0.0, 1.0);
    normal_distribution<double> nd(0.0, 1.0);

    double global_best = 2.0;
    vector<double> best_P(N * M, 0.0);
    double best_I = 0.0;

    for (int trial = 0; trial < restarts; ++trial) {
        vector<double> P(N * M, 0.0);
        vector<int> active;
        int mode = trial % 5;
        if (mode == 0) {
            double scale = (trial % 15 == 0) ? 2.0 : ((trial % 15 == 5) ? 6.0 : 12.0);
            for (int i = 0; i < N * M; ++i) { P[i] = exp(scale * nd(rng)); active.push_back(i); }
        } else if (mode == 1) {
            // Complement-of-identity + extra rows!
            for (int s = 0; s < N; ++s) {
                double w = exp(3.0 * nd(rng));
                for (int c = 0; c < M; ++c) {
                    if (s < M && c == s) {
                        if (u01(rng) < 0.3) { P[s * M + c] = w * 1e-4 * u01(rng); active.push_back(s * M + c); }
                    } else {
                        P[s * M + c] = w * exp(1.5 * nd(rng));
                        active.push_back(s * M + c);
                    }
                }
            }
        } else if (mode == 2) {
            double pzero = 0.25 + 0.35 * u01(rng);
            for (int s = 0; s < N; ++s) {
                int g = rng() % M;
                double w = exp(4.0 * nd(rng));
                for (int c = 0; c < M; ++c) {
                    if (c == g || u01(rng) > pzero) {
                        P[s * M + c] = w * exp(2.0 * nd(rng));
                        active.push_back(s * M + c);
                    }
                }
            }
        } else if (mode == 3) {
            // Heavy background row + light rows with zeros!
            for (int c = 0; c < M; ++c) { P[c] = exp(2.0 * nd(rng)); active.push_back(c); }
            for (int s = 1; s < N; ++s) {
                double w = exp(-3.0 - 4.0 * u01(rng));
                for (int c = 0; c < M; ++c) {
                    if ((s - 1) % M == c && u01(rng) < 0.7) continue;
                    P[s * M + c] = w * exp(2.0 * nd(rng));
                    active.push_back(s * M + c);
                }
            }
        } else {
            if (global_best < 1.5 && trial > 10) {
                P = best_P;
                for (int i = 0; i < N * M; ++i) {
                    if (P[i] > 0) { P[i] *= exp(0.5 * nd(rng)); active.push_back(i); }
                    else if (u01(rng) < 0.25) { P[i] = 1e-4 * u01(rng); active.push_back(i); }
                }
            } else {
                for (int i = 0; i < N * M; ++i) { P[i] = -log(max(1e-15, u01(rng))); active.push_back(i); }
            }
        }

        optimize_nm(ev, P, active, 1500, 1.0, rng);
        optimize_nm(ev, P, active, 1000, 0.12, rng);
        optimize_direct(ev, P, 80, rng);

        double cur_I = 0.0;
        double v = ev.eval(P, &cur_I);
        if (v < global_best) {
            global_best = v;
            best_P = P;
            best_I = cur_I;
        }
    }
    cout << "  Best ratio: " << setprecision(14) << global_best
         << "  diff=" << scientific << setprecision(4) << (global_best - target)
         << "  I=" << best_I << endl;
    for (int s = 0; s < N; ++s) {
        cout << "    [";
        for (int c = 0; c < M; ++c) {
            cout << scientific << setprecision(12) << best_P[s * M + c] << (c + 1 < M ? ", " : "");
        }
        cout << "]," << endl;
    }
    cout << endl;
}

int main() {
    run_case(4, 3, 1e-12, 800, 1001);
    run_case(4, 3, 1e-4,  800, 1002);
    run_case(5, 3, 1e-6,  500, 2001);
    run_case(5, 4, 1e-2,  600, 3001);
    run_case(6, 5, 5e-2,  600, 4001);
    return 0;
}
