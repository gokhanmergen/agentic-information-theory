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

    int run(const std::vector<uint32_t>& cols, int skip = -1, int max_depth = -1) {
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
            if (max_depth >= 0 && d >= max_depth) return d;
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

    void get_allowed(const std::vector<uint32_t>& cols, int skip, int rad, std::vector<uint32_t>& out) {
        run(cols, skip, rad);
        out.clear();
        for (size_t w = 0; w < W; ++w) {
            uint64_t av = ~visited[w];
            while (av) {
                int b = __builtin_ctzll(av);
                out.push_back((uint32_t)((w << 6) | b));
                av &= av - 1;
            }
        }
    }
};

// SA over d(H0) >= 5 codes, choosing the BEST h0 in layer[4] (maximizing N0 - (2R+1) and Rs - R)!
void sa_exact_d5_w0_5(int r, int n0, int budget_ms) {
    BFSScratch sc;
    sc.init(r);
    std::mt19937_64 rng(888111 + r * 997 + n0 * 31);
    std::vector<uint32_t> allowed;

    // Evaluate H0 by testing ALL (or up to 64) h0 in layer[4]!
    auto eval_H0 = [&](const std::vector<uint32_t>& cols, int& best_R, int& best_Rs, int& best_N0, uint32_t& best_h0) -> double {
        int Rs = sc.run(cols, -1);
        best_Rs = Rs;
        if (Rs < 4) return -1e9;
        // Gather candidates from layer[4]
        std::vector<uint32_t> cands;
        for (size_t w = 0; w < sc.W && cands.size() < 32; ++w) {
            uint64_t bits = sc.layers[4][w];
            while (bits && cands.size() < 32) {
                int b = __builtin_ctzll(bits);
                cands.push_back((uint32_t)((w << 6) | b));
                bits &= bits - 1;
            }
        }
        if (cands.empty()) return -1e9;

        double best_sc = -1e9;
        best_R = 99; best_N0 = 0; best_h0 = 0;
        for (uint32_t h0 : cands) {
            int R = 0, max_ab = 0;
            size_t hi0 = h0 >> 6;
            uint32_t lo0 = h0 & 63U;
            // Fast scan of (a, b) pairs
            for (int a = 0; a <= Rs; ++a) {
                for (int b = a; b <= Rs; ++b) {
                    bool hit = false;
                    for (size_t w = 0; w < sc.W; ++w) {
                        uint64_t wa = sc.layers[a][w];
                        if (wa && (wa & permute_xor64(sc.layers[b][w ^ hi0], lo0))) {
                            hit = true;
                            break;
                        }
                    }
                    if (hit) {
                        int d_pair = std::max(a, std::min(b, a + 1));
                        if (d_pair > R) R = d_pair;
                        if (a + b > max_ab) max_ab = a + b;
                    }
                }
            }
            int N0 = 1 + max_ab;
            int delta = N0 - (2 * R + 1);
            int jump = Rs - R;
            double s = 5000.0 * delta + 400.0 * jump + 20.0 * (N0 - 2 * R) - 15.0 * R;
            if (s > best_sc) {
                best_sc = s; best_R = R; best_N0 = N0; best_h0 = h0;
            }
        }
        return best_sc;
    };

    auto t0 = std::chrono::steady_clock::now();
    long long evals = 0;
    int g_delta = -99, g_jump = -99;
    while (std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count() < budget_ms) {
        std::vector<uint32_t> cols;
        for (int i = 0; i < r; ++i) cols.push_back(1U << i);
        bool ok = true;
        for (int i = r; i < n0; ++i) {
            sc.get_allowed(cols, -1, 3, allowed);
            if (allowed.empty()) { ok = false; break; }
            cols.push_back(allowed[rng() % allowed.size()]);
        }
        if (!ok) continue;

        int R, Rs, N0; uint32_t h0;
        double cur = eval_H0(cols, R, Rs, N0, h0);
        ++evals;
        if (cur < -1e8) continue;

        double temp = 120.0;
        for (int step = 0; step < 300; ++step) {
            int c1 = rng() % n0;
            uint32_t old = cols[c1];
            sc.get_allowed(cols, c1, 3, allowed);
            if (allowed.empty()) continue;
            uint32_t nv = allowed[rng() % allowed.size()];
            if (nv == old) continue;
            cols[c1] = nv;

            int nR, nRs, nN0; uint32_t nh0;
            double nxt = eval_H0(cols, nR, nRs, nN0, nh0);
            ++evals;
            bool acc = (nxt > -1e8) && (nxt >= cur || ((rng() >> 11) * (1.0 / 9007199254740992.0) < std::exp((nxt - cur) / temp)));
            if (acc) {
                cur = nxt; R = nR; Rs = nRs; N0 = nN0; h0 = nh0;
                if (N0 - (2 * R + 1) > g_delta) g_delta = N0 - (2 * R + 1);
                if (Rs - R > g_jump) g_jump = Rs - R;
                if (N0 >= 2 * R + 2) {
                    std::cout << "  !!! FOUND EXACT d=5, w_0=5 UNACCEPTABLE !!! r=" << r
                              << " n=" << (n0 + 1) << " R=" << R << " Rs=" << Rs
                              << " N0=" << N0 << " (2R+1=" << (2 * R + 1) << ")\n";
                    std::cout << "    h0=0x" << std::hex << h0 << " H0:";
                    for (uint32_t c : cols) std::cout << " " << c;
                    std::cout << std::dec << "\n";
                    return;
                }
            } else {
                cols[c1] = old;
            }
            temp = std::max(2.0, temp * 0.99);
        }
    }
    std::cout << "SA exact d=5,w0=5 [r=" << r << ", n=" << (n0 + 1) << "] evals=" << evals
              << " | best_delta=" << g_delta << " best_jump=" << g_jump << "\n";
}

int main() {
    sa_exact_d5_w0_5(8, 12, 1500);
    sa_exact_d5_w0_5(8, 13, 1500);
    sa_exact_d5_w0_5(8, 14, 1500);
    sa_exact_d5_w0_5(9, 14, 1500);
    sa_exact_d5_w0_5(9, 15, 1500);
    sa_exact_d5_w0_5(9, 16, 1500);
    sa_exact_d5_w0_5(10, 16, 1500);
    sa_exact_d5_w0_5(10, 17, 1500);
    sa_exact_d5_w0_5(10, 18, 1500);
    sa_exact_d5_w0_5(11, 18, 1500);
    sa_exact_d5_w0_5(11, 19, 1500);
    sa_exact_d5_w0_5(11, 20, 1500);
    return 0;
}
