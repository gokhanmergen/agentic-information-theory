#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <vector>

static inline uint64_t permute_xor64(uint64_t x, uint32_t m) {
    if (m & 1)  x = ((x & 0x5555555555555555ULL) << 1)  | ((x >> 1)  & 0x5555555555555555ULL);
    if (m & 2)  x = ((x & 0x3333333333333333ULL) << 2)  | ((x >> 2)  & 0x3333333333333333ULL);
    if (m & 4)  x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x >> 4)  & 0x0F0F0F0F0F0F0F0FULL);
    if (m & 8)  x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x >> 8)  & 0x00FF00FF00FF00FFULL);
    if (m & 16) x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFULL);
    if (m & 32) x = (x << 32) | (x >> 32);
    return x;
}

struct BFSScratch {
    int r = 0;
    size_t V = 0, W = 0;
    static constexpr int MAX_LAYERS = 24;
    std::vector<uint64_t> visited;
    std::vector<uint64_t> layers[MAX_LAYERS];

    void init(int r_) {
        r = r_;
        V = 1ULL << r;
        W = (r >= 6) ? (V >> 6) : 1;
        visited.resize(W);
        for (int i = 0; i < MAX_LAYERS; ++i) layers[i].resize(W);
    }

    int run(const std::vector<uint32_t>& cols, int skip = -1) {
        size_t hi[64];
        uint32_t lo[64];
        int ng = 0;
        for (int i = 0; i < (int)cols.size(); ++i) {
            if (i == skip || cols[i] == 0) continue;
            hi[ng] = cols[i] >> 6;
            lo[ng] = cols[i] & 63U;
            ++ng;
        }
        std::memset(visited.data(), 0, W * sizeof(uint64_t));
        std::memset(layers[0].data(), 0, W * sizeof(uint64_t));
        visited[0] = 1ULL;
        layers[0][0] = 1ULL;
        size_t total = 1;
        int d = 0;
        while (total < V) {
            if (d + 1 >= MAX_LAYERS) return -1;
            uint64_t* cur = layers[d].data();
            uint64_t* nxt = layers[d + 1].data();
            std::memset(nxt, 0, W * sizeof(uint64_t));
            for (int g = 0; g < ng; ++g) {
                size_t hg = hi[g];
                uint32_t lg = lo[g];
                for (size_t w = 0; w < W; ++w) {
                    uint64_t fw = cur[w];
                    if (fw) nxt[w ^ hg] |= permute_xor64(fw, lg);
                }
            }
            size_t added = 0;
            for (size_t w = 0; w < W; ++w) {
                uint64_t nf = nxt[w] & ~visited[w];
                nxt[w] = nf;
                if (nf) {
                    visited[w] |= nf;
                    added += __builtin_popcountll(nf);
                }
            }
            if (added == 0) return -1;
            total += added;
            ++d;
        }
        return d;
    }

    int exact_norm(int Rs, uint32_t h_i, int* hits_2R = nullptr, int R = 0) const {
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        if (hits_2R) *hits_2R = 0;
        int best = 1;
        for (int sum = 2 * Rs; sum >= 0; --sum) {
            int a_min = std::max(0, sum - Rs);
            int a_max = std::min(Rs, sum / 2);
            int hits = 0;
            for (int a = a_min; a <= a_max; ++a) {
                int b = sum - a;
                for (size_t w = 0; w < W; ++w) {
                    uint64_t wa = layers[a][w];
                    if (wa) {
                        uint64_t ov = wa & permute_xor64(layers[b][w ^ hi_i], lo_i);
                        if (ov) hits += __builtin_popcountll(ov);
                    }
                }
            }
            if (hits > 0) {
                if (best == 1) best = 1 + sum;
                if (hits_2R && sum == 2 * R) *hits_2R = hits;
                if (!hits_2R || sum <= 2 * R) return best;
            }
        }
        return best;
    }
};

// SA on Z2-symmetric weight-5 codeword!
void sa_z2_w5(int r, int n_pairs, int n_fixed, int swap_pairs, int budget_ms) {
    auto apply_S = [&](uint32_t v) {
        auto sw = [&](uint32_t x, int a, int b) {
            uint32_t ba = (x >> a) & 1, bb = (x >> b) & 1;
            if (ba != bb) x ^= (1U << a) | (1U << b);
            return x;
        };
        v = sw(v, 0, 1);
        for (int p = 1; p < swap_pairs; ++p) v = sw(v, 2 + 2 * p, 3 + 2 * p);
        return v;
    };
    auto proj_fix = [&](uint32_t v) {
        if (((v >> 0) & 1) != ((v >> 1) & 1)) v ^= 2;
        for (int p = 1; p < swap_pairs; ++p) {
            int a = 2 + 2 * p, b = 3 + 2 * p;
            if (((v >> a) & 1) != ((v >> b) & 1)) v ^= (1U << b);
        }
        return v;
    };

    BFSScratch sc;
    sc.init(r);
    uint32_t mask = (1U << r) - 1;
    std::mt19937_64 rng(999111 + r * 31 + n_pairs * 7 + n_fixed);

    auto t0 = std::chrono::steady_clock::now();
    int best_delta = -99, best_jump = -99, hits = 0;
    long long evals = 0;

    while (std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count() < budget_ms) {
        std::vector<uint32_t> pairs(n_pairs), fixed(n_fixed);
        for (int i = 0; i < n_pairs; ++i) pairs[i] = 1 + (rng() % mask);
        for (int i = 0; i < n_fixed; ++i) fixed[i] = proj_fix(1 + (rng() % mask));

        auto build_and_eval = [&](int& R_out, int& R0_out, int& N0_out) -> double {
            std::vector<uint32_t> cols = {1, 2, 4, 8, 15};
            for (uint32_t v : pairs) {
                uint32_t sv = apply_S(v);
                cols.push_back(v);
                if (sv != v) cols.push_back(sv);
            }
            for (uint32_t v : fixed) if (v) cols.push_back(v);
            int R = sc.run(cols, -1);
            R_out = R;
            if (R < 3) return -1e9;
            int R0 = sc.run(cols, 0);
            R0_out = R0;
            if (R0 < 0) return -1e9;
            int h2R = 0;
            int N0 = sc.exact_norm(R0, cols[0], &h2R, R);
            N0_out = N0;
            double s = 2000.0 * (N0 - (2 * R + 1)) + 200.0 * (R0 - R) + 0.5 * std::min(h2R, 100) - 10.0 * R;
            return s;
        };

        int R, R0, N0;
        double cur = build_and_eval(R, R0, N0);
        ++evals;
        if (cur < -1e8) continue;

        double temp = 80.0;
        for (int step = 0; step < 600; ++step) {
            bool mod_pair = (n_pairs > 0) && (n_fixed == 0 || (rng() & 1));
            int idx = mod_pair ? (rng() % n_pairs) : (rng() % n_fixed);
            uint32_t old = mod_pair ? pairs[idx] : fixed[idx];
            uint32_t nv = (rng() & 1) ? (old ^ (1U << (rng() % r))) : (1 + (rng() % mask));
            if (!mod_pair) nv = proj_fix(nv);
            if (nv == 0) nv = 1;
            if (mod_pair) pairs[idx] = nv; else fixed[idx] = nv;

            int nR, nR0, nN0;
            double nxt = build_and_eval(nR, nR0, nN0);
            ++evals;
            bool acc = (nxt > -1e8) && (nxt >= cur || ((rng() >> 11) * (1.0 / 9007199254740992.0) < std::exp((nxt - cur) / temp)));
            if (acc) {
                cur = nxt; R = nR; R0 = nR0; N0 = nN0;
                int delta = N0 - (2 * R + 1);
                if (delta > best_delta) best_delta = delta;
                if (R0 - R > best_jump) best_jump = R0 - R;
                if (delta >= 1) {
                    ++hits;
                    std::cout << "  !!! FOUND 2/5 UNACC IN Z2-W5 !!! r=" << r << " R=" << R
                              << " R0=" << R0 << " N0=" << N0 << " (2R+1=" << (2 * R + 1) << ")\n";
                    std::cout << "    pairs:";
                    for (uint32_t v : pairs) std::cout << " 0x" << std::hex << v;
                    std::cout << " fixed:";
                    for (uint32_t v : fixed) std::cout << " 0x" << v;
                    std::cout << std::dec << "\n";
                    return;
                }
            } else {
                if (mod_pair) pairs[idx] = old; else fixed[idx] = old;
            }
            temp = std::max(1.5, temp * 0.994);
        }
    }
    std::cout << "SA Z2-w5 r=" << r << " (p=" << n_pairs << ",f=" << n_fixed << ",sw=" << swap_pairs
              << ") evals=" << evals << " | best_delta=" << best_delta << " best_jump=" << best_jump << " hits=" << hits << "\n";
}

// Same for Z2-w6 (weight-6 codeword {0,1,2,3,4,5}, involution swaps 0<->1)!!
void sa_z2_w6(int r, int n_pairs, int n_fixed, int swap_pairs, int budget_ms) {
    auto apply_S = [&](uint32_t v) {
        auto sw = [&](uint32_t x, int a, int b) {
            uint32_t ba = (x >> a) & 1, bb = (x >> b) & 1;
            if (ba != bb) x ^= (1U << a) | (1U << b);
            return x;
        };
        v = sw(v, 0, 1);
        for (int p = 1; p < swap_pairs; ++p) v = sw(v, 3 + 2 * p, 4 + 2 * p);
        return v;
    };
    auto proj_fix = [&](uint32_t v) {
        if (((v >> 0) & 1) != ((v >> 1) & 1)) v ^= 2;
        for (int p = 1; p < swap_pairs; ++p) {
            int a = 3 + 2 * p, b = 4 + 2 * p;
            if (((v >> a) & 1) != ((v >> b) & 1)) v ^= (1U << b);
        }
        return v;
    };

    BFSScratch sc;
    sc.init(r);
    uint32_t mask = (1U << r) - 1;
    std::mt19937_64 rng(555333 + r * 31 + n_pairs * 7 + n_fixed);

    auto t0 = std::chrono::steady_clock::now();
    int best_delta = -99, best_jump = -99, hits = 0;
    long long evals = 0;

    while (std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count() < budget_ms) {
        std::vector<uint32_t> pairs(n_pairs), fixed(n_fixed);
        for (int i = 0; i < n_pairs; ++i) pairs[i] = 1 + (rng() % mask);
        for (int i = 0; i < n_fixed; ++i) fixed[i] = proj_fix(1 + (rng() % mask));

        auto build_and_eval = [&](int& R_out, int& R0_out, int& N0_out) -> double {
            // weight-6 codeword: 1, 2, 4, 8, 16, 31!
            std::vector<uint32_t> cols = {1, 2, 4, 8, 16, 31};
            for (uint32_t v : pairs) {
                uint32_t sv = apply_S(v);
                cols.push_back(v);
                if (sv != v) cols.push_back(sv);
            }
            for (uint32_t v : fixed) if (v) cols.push_back(v);
            int R = sc.run(cols, -1);
            R_out = R;
            if (R < 3) return -1e9;
            int R0 = sc.run(cols, 0);
            R0_out = R0;
            if (R0 < 0) return -1e9;
            int h2R = 0;
            int N0 = sc.exact_norm(R0, cols[0], &h2R, R);
            N0_out = N0;
            return 2000.0 * (N0 - (2 * R + 1)) + 200.0 * (R0 - R) + 0.5 * std::min(h2R, 100) - 10.0 * R;
        };

        int R, R0, N0;
        double cur = build_and_eval(R, R0, N0);
        ++evals;
        if (cur < -1e8) continue;

        double temp = 80.0;
        for (int step = 0; step < 600; ++step) {
            bool mod_pair = (n_pairs > 0) && (n_fixed == 0 || (rng() & 1));
            int idx = mod_pair ? (rng() % n_pairs) : (rng() % n_fixed);
            uint32_t old = mod_pair ? pairs[idx] : fixed[idx];
            uint32_t nv = (rng() & 1) ? (old ^ (1U << (rng() % r))) : (1 + (rng() % mask));
            if (!mod_pair) nv = proj_fix(nv);
            if (nv == 0) nv = 1;
            if (mod_pair) pairs[idx] = nv; else fixed[idx] = nv;

            int nR, nR0, nN0;
            double nxt = build_and_eval(nR, nR0, nN0);
            ++evals;
            bool acc = (nxt > -1e8) && (nxt >= cur || ((rng() >> 11) * (1.0 / 9007199254740992.0) < std::exp((nxt - cur) / temp)));
            if (acc) {
                cur = nxt; R = nR; R0 = nR0; N0 = nN0;
                int delta = N0 - (2 * R + 1);
                if (delta > best_delta) best_delta = delta;
                if (R0 - R > best_jump) best_jump = R0 - R;
                if (delta >= 1) {
                    ++hits;
                    std::cout << "  !!! FOUND 2/6 UNACC IN Z2-W6 !!! r=" << r << " R=" << R
                              << " R0=" << R0 << " N0=" << N0 << " (2R+1=" << (2 * R + 1) << ")\n";
                    return;
                }
            } else {
                if (mod_pair) pairs[idx] = old; else fixed[idx] = old;
            }
            temp = std::max(1.5, temp * 0.994);
        }
    }
    std::cout << "SA Z2-w6 r=" << r << " (p=" << n_pairs << ",f=" << n_fixed << ",sw=" << swap_pairs
              << ") evals=" << evals << " | best_delta=" << best_delta << " best_jump=" << best_jump << " hits=" << hits << "\n";
}

int main() {
    sa_z2_w5(7, 3, 2, 1, 1500);
    sa_z2_w5(7, 4, 1, 2, 1500);
    sa_z2_w5(8, 4, 2, 2, 1500);
    sa_z2_w5(8, 5, 2, 2, 1500);
    sa_z2_w5(9, 5, 2, 3, 1500);
    sa_z2_w5(10, 6, 2, 3, 2000);
    sa_z2_w5(11, 7, 2, 3, 2000);
    std::cout << "\n";
    sa_z2_w6(8, 4, 2, 2, 1500);
    sa_z2_w6(9, 5, 2, 2, 1500);
    sa_z2_w6(10, 6, 2, 3, 1500);
    return 0;
}
