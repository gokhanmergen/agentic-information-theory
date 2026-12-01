#include <iostream>
#include <vector>
#include <cmath>
#include <random>
#include <algorithm>
#include <iomanip>
#include <numeric>
#include <string>

using namespace std;

// Generate all partitions of N elements into at most M (or exactly M) non-empty blocks
// Since merging blocks can only decrease MI (data processing), max over f: [N] -> [M]
// is always attained by a partition into exactly M non-empty blocks (when N >= M).
void gen_partitions(int N, int M, int idx, int used, vector<int>& cur, vector<vector<int>>& out) {
    if (idx == N) {
        if (used == M) out.push_back(cur);
        return;
    }
    int rem = N - idx;
    // Try existing blocks if enough remaining elements to fill M - used blocks
    if (rem > M - used) {
        for (int b = 0; b < used; ++b) {
            cur[idx] = b;
            gen_partitions(N, M, idx + 1, used, cur, out);
        }
    }
    // Try new block if used < M
    if (used < M) {
        cur[idx] = used;
        gen_partitions(N, M, idx + 1, used + 1, cur, out);
    }
}

inline double xlogx(double x) {
    return (x > 1e-300) ? x * log(x) : 0.0;
}

// Given unnormalized nonnegative matrix P of size N x M (stored flat), compute ratio
// max_f I(f(S); C) / I(S; C).
// Uses natural log (ratio is base-independent).
// Actually: I(S; C) = sum_{s,c} p(s,c) log p(s,c) - sum_s p(s) log p(s) - sum_c p(c) log p(c) + (sum p) log (sum p)
// Wait: for normalized P (sum = 1):
// H(C) - H(C|S) = (-sum_c p_c log p_c) - (sum_s p_s log p_s - sum_{s,c} p_{s,c} log p_{s,c})
// Better: G(r) = sum_c xlogx(r_c) - xlogx(sum_c r_c)  [note: this is -rowEnt * ln 2, convex!]
// Then I(S; C) = sum_s G(r_s) - G(T), where T = sum_s r_s.
// And I(f(S); C) = sum_b G(R_b) - G(T), where R_b = sum_{s in b} r_s!
// Since G is 1-homogeneous, we don't even need to normalize P! (Except to avoid underflow/overflow.)
struct Evaluator {
    int N, M;
    vector<vector<int>> parts;

    Evaluator(int n, int m) : N(n), M(m) {
        vector<int> cur(N, 0);
        gen_partitions(N, M, 0, 0, cur, parts);
    }

    inline double G_vec(const double* r) const {
        double s = 0.0, acc = 0.0;
        for (int c = 0; c < M; ++c) {
            double v = r[c];
            s += v;
            acc += xlogx(v);
        }
        return acc - xlogx(s);
    }

    double eval(const vector<double>& P, double* out_I = nullptr, int* best_idx = nullptr) const {
        double T[16] = {0.0};
        double sum_all = 0.0;
        for (int s = 0; s < N; ++s) {
            for (int c = 0; c < M; ++c) {
                double v = P[s * M + c];
                T[c] += v;
                sum_all += v;
            }
        }
        if (sum_all <= 1e-300) return 2.0;
        double inv_sum = 1.0 / sum_all;
        double Pn[16 * 16];
        for (int i = 0; i < N * M; ++i) Pn[i] = P[i] * inv_sum;
        for (int c = 0; c < M; ++c) T[c] *= inv_sum;

        double GT = G_vec(T);
        double sum_G = 0.0;
        for (int s = 0; s < N; ++s) {
            sum_G += G_vec(&Pn[s * M]);
        }
        double I_SC = sum_G - GT;
        if (out_I) *out_I = I_SC;
        if (I_SC <= 1e-13) return 2.0; // avoid numerical noise near 0

        double best_I = -1.0;
        int bidx = 0;
        double B[16 * 16];
        for (int pi = 0; pi < (int)parts.size(); ++pi) {
            const auto& p = parts[pi];
            for (int b = 0; b < M * M; ++b) B[b] = 0.0;
            for (int s = 0; s < N; ++s) {
                int b = p[s];
                for (int c = 0; c < M; ++c) {
                    B[b * M + c] += Pn[s * M + c];
                }
            }
            double sum_Gb = 0.0;
            for (int b = 0; b < M; ++b) {
                sum_Gb += G_vec(&B[b * M]);
            }
            double If = sum_Gb - GT;
            if (If > best_I) {
                best_I = If;
                bidx = pi;
            }
        }
        if (best_idx) *best_idx = bidx;
        return best_I / I_SC;
    }
};

// Nelder-Mead in log-space or direct constrained space (nonnegative with mask)
double optimize_nm(const Evaluator& ev, vector<double>& x, const vector<int>& active_idx, int max_iter, double step_scale, mt19937_64& rng) {
    int d = (int)active_idx.size();
    if (d <= 1) return ev.eval(x);

    auto eval_z = [&](const vector<double>& z) -> double {
        vector<double> P(ev.N * ev.M, 0.0);
        double maxz = -1e300;
        for (double v : z) if (v > maxz) maxz = v;
        for (int i = 0; i < d; ++i) {
            double v = z[i] - maxz;
            P[active_idx[i]] = (v < -700.0) ? 0.0 : exp(v);
        }
        return ev.eval(P);
    };

    vector<double> z0(d);
    for (int i = 0; i < d; ++i) {
        z0[i] = log(max(x[active_idx[i]], 1e-30));
    }

    // Build simplex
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
        for (int i = 0; i < d; ++i) {
            const auto& v = simp[order[i]];
            for (int j = 0; j < d; ++j) centroid[j] += v[j];
        }
        for (int j = 0; j < d; ++j) centroid[j] /= d;

        // Reflection
        for (int j = 0; j < d; ++j) xr[j] = centroid[j] + 1.0 * (centroid[j] - simp[worst][j]);
        double fr = eval_z(xr);
        if (fr < fval[second_worst] && fr >= fval[best]) {
            simp[worst] = xr;
            fval[worst] = fr;
        } else if (fr < fval[best]) {
            // Expansion
            for (int j = 0; j < d; ++j) xe[j] = centroid[j] + 2.0 * (xr[j] - centroid[j]);
            double fe = eval_z(xe);
            if (fe < fr) { simp[worst] = xe; fval[worst] = fe; }
            else { simp[worst] = xr; fval[worst] = fr; }
        } else {
            // Contraction
            bool outside = (fr < fval[worst]);
            for (int j = 0; j < d; ++j)
                xc[j] = centroid[j] + (outside ? 0.5 * (xr[j] - centroid[j]) : -0.5 * (centroid[j] - simp[worst][j]));
            double fc = eval_z(xc);
            if (fc < (outside ? fr : fval[worst])) {
                simp[worst] = xc;
                fval[worst] = fc;
            } else {
                // Shrink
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

// Coordinate / pattern search directly on P >= 0 (allows hitting exact 0!)
double optimize_direct(const Evaluator& ev, vector<double>& P, int rounds, mt19937_64& rng) {
    int NM = ev.N * ev.M;
    double cur = ev.eval(P);
    double step = 0.2;
    for (int r = 0; r < rounds; ++r) {
        bool improved = false;
        for (int i = 0; i < NM; ++i) {
            double old = P[i];
            // Try multiplicative and additive perturbations, plus exact zero
            double cands[5] = {
                old * (1.0 + step),
                old * max(0.0, 1.0 - step),
                old + step * 0.1,
                max(0.0, old - step * 0.1),
                0.0
            };
            double best_v = cur;
            double best_p = old;
            for (double c : cands) {
                if (c == old) continue;
                P[i] = c;
                double val = ev.eval(P);
                if (val < best_v - 1e-14) {
                    best_v = val;
                    best_p = c;
                    improved = true;
                }
            }
            P[i] = best_p;
            cur = best_v;
        }
        // Also try random direction perturbations
        normal_distribution<double> nd(0.0, 1.0);
        for (int t = 0; t < 30; ++t) {
            vector<double> P2 = P;
            for (int i = 0; i < NM; ++i) {
                if (P[i] > 0) P2[i] = max(0.0, P[i] * exp(step * 0.3 * nd(rng)));
                else if (nd(rng) > 1.5) P2[i] = step * 1e-3;
            }
            double val = ev.eval(P2);
            if (val < cur - 1e-14) {
                P = P2;
                cur = val;
                improved = true;
            }
        }
        if (!improved) step *= 0.5;
        if (step < 1e-11) break;
    }
    double s = accumulate(P.begin(), P.end(), 0.0);
    if (s > 0) for (double& v : P) v /= s;
    return cur;
}

void run_case(int N, int M, int n_restarts, uint64_t seed) {
    Evaluator ev(N, M);
    double target = (double)(M - 1) / (double)(N - 1);
    cout << "=== (N=" << N << ", M=" << M << ")  #partitions=" << ev.parts.size()
         << "  conjectured=" << fixed << setprecision(10) << target << " ===" << endl;

    mt19937_64 rng(seed);
    uniform_real_distribution<double> u01(0.0, 1.0);
    normal_distribution<double> nd(0.0, 1.0);

    double global_best = 2.0;
    vector<double> best_P(N * M, 0.0);
    double best_I = 0.0;

    for (int trial = 0; trial < n_restarts; ++trial) {
        vector<double> P(N * M, 0.0);
        vector<int> active;

        int mode = trial % 6;
        if (mode == 0) {
            // Dense random with moderate to extreme log-scale
            double scale = (trial % 18 == 0) ? 1.5 : ((trial % 18 == 6) ? 5.0 : 12.0);
            for (int i = 0; i < N * M; ++i) {
                P[i] = exp(scale * nd(rng));
                active.push_back(i);
            }
        } else if (mode == 1) {
            // Sparse / boundary: each row has 1 or 2 nonzeros (edges/vertices of simplex)
            // with widely varying row weights!
            for (int s = 0; s < N; ++s) {
                double w = exp(6.0 * nd(rng));
                int k = 1 + (rng() % M); // 1..M nonzeros in row s
                vector<int> cols(M);
                iota(cols.begin(), cols.end(), 0);
                shuffle(cols.begin(), cols.end(), rng);
                for (int j = 0; j < k; ++j) {
                    int idx = s * M + cols[j];
                    P[idx] = w * exp(2.0 * nd(rng));
                    active.push_back(idx);
                }
            }
        } else if (mode == 2) {
            // Exact zero pattern: randomly zero out 20%-60% of entries
            double pzero = 0.2 + 0.4 * u01(rng);
            for (int s = 0; s < N; ++s) {
                int guaranteed = rng() % M;
                double w = exp(4.0 * nd(rng));
                for (int c = 0; c < M; ++c) {
                    if (c == guaranteed || u01(rng) > pzero) {
                        int idx = s * M + c;
                        P[idx] = w * exp(2.0 * nd(rng));
                        active.push_back(idx);
                    }
                }
            }
        } else if (mode == 3) {
            // Cyclic boundary + interior points (inspired by the (3,3,2) counterexample!)
            for (int s = 0; s < N; ++s) {
                double w = exp(3.0 * nd(rng));
                if (s < M) {
                    // Put on cyclic edge (s, (s+1)%M)
                    int c1 = s, c2 = (s + 1) % M;
                    P[s * M + c1] = w * (0.1 + 0.9 * u01(rng));
                    P[s * M + c2] = w * (0.1 + 0.9 * u01(rng));
                    active.push_back(s * M + c1);
                    active.push_back(s * M + c2);
                    if (u01(rng) < 0.3) {
                        int c3 = (s + 2) % M;
                        P[s * M + c3] = w * 0.05 * u01(rng);
                        active.push_back(s * M + c3);
                    }
                } else {
                    for (int c = 0; c < M; ++c) {
                        if (u01(rng) < 0.7 || c == (s % M)) {
                            P[s * M + c] = w * exp(1.5 * nd(rng));
                            active.push_back(s * M + c);
                        }
                    }
                }
            }
        } else if (mode == 4) {
            // Vertices + barycenter / edge-midpoints with asymmetric weights
            for (int s = 0; s < N; ++s) {
                double w = exp(5.0 * nd(rng));
                if (s < M) {
                    // Near vertex s
                    for (int c = 0; c < M; ++c) {
                        P[s * M + c] = w * ((c == s) ? 1.0 : exp(-4.0 - 4.0 * u01(rng)));
                        active.push_back(s * M + c);
                    }
                } else {
                    // Interior or face
                    for (int c = 0; c < M; ++c) {
                        P[s * M + c] = w * exp(1.0 * nd(rng));
                        active.push_back(s * M + c);
                    }
                }
            }
        } else {
            // Perturb global_best if found, else Dirichlet-like
            if (global_best < 1.5 && trial > 10) {
                P = best_P;
                for (int i = 0; i < N * M; ++i) {
                    if (P[i] > 0) {
                        P[i] *= exp(0.5 * nd(rng));
                        active.push_back(i);
                    } else if (u01(rng) < 0.25) {
                        P[i] = 1e-4 * u01(rng);
                        active.push_back(i);
                    }
                }
            } else {
                for (int i = 0; i < N * M; ++i) {
                    P[i] = -log(max(1e-15, u01(rng)));
                    active.push_back(i);
                }
            }
        }

        double val = optimize_nm(ev, P, active, 1500, 1.0, rng);
        val = optimize_nm(ev, P, active, 1000, 0.15, rng);
        val = optimize_direct(ev, P, 80, rng);

        double cur_I = 0.0;
        double check_val = ev.eval(P, &cur_I);
        if (check_val < global_best) {
            global_best = check_val;
            best_P = P;
            best_I = cur_I;
            if (global_best < target - 1e-7) {
                cout << "  !!! COUNTEREXAMPLE CANDIDATE FOUND at trial " << trial
                     << ": ratio=" << setprecision(12) << global_best
                     << " < " << target << "  (I=" << best_I << ") !!!" << endl;
            }
        }
    }

    cout << "  Best ratio: " << setprecision(12) << global_best
         << "  (diff from target: " << scientific << setprecision(4) << (global_best - target)
         << ", I=" << best_I << ")" << fixed << endl;
    cout << "  Best P (normalized):" << endl;
    for (int s = 0; s < N; ++s) {
        cout << "    row " << s << ":";
        for (int c = 0; c < M; ++c) {
            cout << " " << setprecision(6) << best_P[s * M + c];
        }
        cout << endl;
    }
    cout << endl;
}

int main(int argc, char** argv) {
    int restarts = (argc > 1) ? stoi(argv[1]) : 400;
    run_case(4, 3, restarts, 101);
    run_case(5, 3, restarts, 202);
    run_case(5, 4, restarts, 303);
    run_case(6, 3, restarts / 2, 404);
    run_case(6, 4, restarts / 2, 505);
    run_case(6, 5, restarts, 606);
    return 0;
}
