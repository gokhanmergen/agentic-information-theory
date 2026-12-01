#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>

using namespace std;

double M1[16][16], M2[16][16];

void init_M() {
    memset(M1, 0, sizeof(M1));
    memset(M2, 0, sizeof(M2));
    int k = 6;
    for (int src = 0; src < 16; ++src) {
        int a1 = (src >> 3) & 1, b1 = (src >> 2) & 1, c1 = (src >> 1) & 1, d1 = src & 1;
        int w = (a1 << 5) | (b1 << 4) | (c1 << 1) | d1;
        for (int g = 1; g <= 2; ++g) {
            int l = k + g;
            int pcnt[16] = {}, scnt[16] = {};
            for (int x = 0; x < (1 << l); ++x) {
                int a2 = (x >> (l - 1)) & 1, b2 = (x >> (l - 2)) & 1;
                int c2 = (x >> 1) & 1, d2 = x & 1;
                int dst = (a2 << 3) | (b2 << 2) | (c2 << 1) | d2;
                if ((x >> g) == w) pcnt[dst]++;
                if ((x & ((1 << k) - 1)) == w) scnt[dst]++;
            }
            for (int dst = 0; dst < 16; ++dst) {
                double val = double(pcnt[dst] + scnt[dst]) / double(1 << g);
                if (g == 1) M1[src][dst] = val;
                else M2[src][dst] = val;
            }
        }
    }
}

bool fits_order(const vector<double>& a, const vector<int>& gaps, const array<int, 16>& ord) {
    int m = (int)a.size();
    double sum_prev[16] = {};     // sum_{s < t-1} X[s]
    double prev_x[16] = {};       // X[t-1]
    double cur_x[16];
    for (int t = 0; t < m; ++t) {
        double blk[16] = {};
        if (t > 0) {
            const auto& Mlast = (gaps[t - 1] == 1) ? M1 : M2;
            for (int src = 0; src < 16; ++src) {
                double sp = sum_prev[src];
                double px = prev_x[src];
                if (sp > 0) {
                    for (int dst = 0; dst < 16; ++dst) blk[dst] += sp * M2[src][dst];
                }
                if (px > 0) {
                    for (int dst = 0; dst < 16; ++dst) blk[dst] += px * Mlast[src][dst];
                }
            }
        }
        double rem = a[t];
        memset(cur_x, 0, sizeof(cur_x));
        for (int idx = 0; idx < 16 && rem > 1e-13; ++idx) {
            int b = ord[idx];
            double av = 0.0625 - blk[b];
            if (av > 0.0) {
                double put = (rem < av) ? rem : av;
                cur_x[b] = put;
                rem -= put;
            }
        }
        if (rem > 1e-11) return false;
        if (t > 0) {
            for (int b = 0; b < 16; ++b) sum_prev[b] += prev_x[b];
        }
        memcpy(prev_x, cur_x, sizeof(cur_x));
    }
    return true;
}

double max_K(const vector<double>& rw, const vector<int>& gaps, const vector<array<int, 16>>& orders) {
    double lo = 0.5, hi = 0.85;
    vector<double> a(rw.size());
    for (int it = 0; it < 28; ++it) {
        double mid = 0.5 * (lo + hi);
        for (size_t i = 0; i < rw.size(); ++i) a[i] = mid * rw[i];
        bool ok = false;
        for (auto& o : orders) {
            if (fits_order(a, gaps, o)) { ok = true; break; }
        }
        if (ok) lo = mid;
        else hi = mid;
    }
    return lo;
}

int main() {
    init_M();
    array<int, 16> ord_lex = {0,1,2,3, 4,5,6,7, 8,9,10,11, 12,13,14,15};
    array<int, 16> ord_quad = {6,2,4,0, 5,1,7,3, 10,8,14,12, 9,13,11,15};
    array<int, 16> ord_col = {0,4,8,12, 1,5,9,13, 2,6,10,14, 3,7,11,15};
    // smart lex: rows [01,00,10,11]=[1,0,2,3], cols [10,00,01,11]=[2,0,1,3]
    array<int, 16> ord_slex = {6,4,5,7, 2,0,1,3, 10,8,9,11, 14,12,13,15};
    array<int, 16> ord_diag = {0,1,4,2,5,8,3,6,9,12,7,10,13,11,14,15};
    // smart diag: remap rows [1,0,2,3] cols [2,0,1,3]
    int rmap[4] = {1,0,2,3}, cmap[4] = {2,0,1,3};
    array<int, 16> ord_sdiag;
    {
        vector<pair<int,int>> v;
        for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) v.push_back({r + c, (rmap[r] << 2) | cmap[c]});
        sort(v.begin(), v.end());
        for (int i = 0; i < 16; ++i) ord_sdiag[i] = v[i].second;
    }
    // Also a "quad2" order that fills Q00=(6,2,4,0), Q10=(10,8,14,12), Q01=(5,1,7,3), Q11=(9,13,11,15)
    // and "quad_diag" that interleaves Q01/Q10!
    array<int, 16> ord_qint = {6,2,4,0, 5,10,1,8, 7,14,3,12, 9,13,11,15};
    // Also a 2x2-block-row order: first fill 2x2 block Q00, then Q01+Q10, wait that's quad!
    // What about filling row0+row1? That's lex!

    vector<pair<string, vector<array<int, 16>>>> suites = {
        {"2 orders (quad, slex)", {ord_quad, ord_slex}},
        {"3 orders (quad, lex, sdiag)", {ord_quad, ord_lex, ord_sdiag}},
        {"6 orders (quad, lex, col, slex, sdiag, qint)", {ord_quad, ord_lex, ord_col, ord_slex, ord_sdiag, ord_qint}},
    };

    mt19937_64 rng(20261130);
    uniform_real_distribution<double> U(0.0, 1.0);
    normal_distribution<double> N(0.0, 1.0);

    for (auto& [name, ords] : suites) {
        for (int mode = 0; mode < 2; ++mode) { // mode 0: all gap>=2, mode 1: arbitrary gaps in {1, 2}
            double best_K = 1.0;
            vector<double> best_rw;
            vector<int> best_gaps;
            for (int restart = 0; restart < 400; ++restart) {
                int m = (restart < 250) ? (2 + (restart % 12)) : (15 + (restart % 20));
                vector<int> gaps(m - 1, 2);
                if (mode == 1) {
                    for (int i = 0; i < m - 1; ++i) gaps[i] = (U(rng) < 0.5) ? 1 : 2;
                }
                vector<double> rw(m);
                double s = 0;
                double shape = (restart % 3 == 0) ? 0.2 : ((restart % 3 == 1) ? 1.0 : 3.0);
                gamma_distribution<double> G(shape, 1.0);
                for (int i = 0; i < m; ++i) { rw[i] = G(rng); s += rw[i]; }
                for (int i = 0; i < m; ++i) rw[i] /= s;

                double cur_K = max_K(rw, gaps, ords);
                for (int step = 0; step < 600; ++step) {
                    vector<double> nrw = rw;
                    vector<int> ngaps = gaps;
                    double temp = 0.005 * exp(-step / 120.0);
                    if (mode == 0 || U(rng) < 0.85) {
                        int idx = rng() % m;
                        double scale = 0.25 * exp(-step / 180.0);
                        nrw[idx] = max(0.0, nrw[idx] + N(rng) * scale);
                        if (U(rng) < 0.15) nrw[idx] = 0.0;
                        double ns = 0;
                        for (double v : nrw) ns += v;
                        if (ns <= 0) continue;
                        for (double& v : nrw) v /= ns;
                    } else {
                        int idx = rng() % (m - 1);
                        ngaps[idx] = 3 - ngaps[idx];
                    }
                    double nk = max_K(nrw, ngaps, ords);
                    if (nk < cur_K || U(rng) < exp((cur_K - nk) / temp)) {
                        cur_K = nk;
                        rw = std::move(nrw);
                        gaps = std::move(ngaps);
                        if (cur_K < best_K) {
                            best_K = cur_K;
                            best_rw = rw;
                            best_gaps = gaps;
                        }
                    }
                }
            }
            cout << name << " [mode=" << (mode == 0 ? "gap>=2" : "mixed") << "]: ADVERSARIAL MIN K = " << best_K << "\n";
            cout << "  m=" << best_rw.size() << ", a=[";
            for (size_t i = 0; i < best_rw.size(); ++i) {
                if (best_rw[i] * best_K > 1e-4) cout << i << ":" << best_rw[i] * best_K << " ";
            }
            cout << "]\n";
        }
    }
    return 0;
}
