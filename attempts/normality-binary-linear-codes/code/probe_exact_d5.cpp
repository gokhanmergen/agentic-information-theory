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

// Probe: build d >= 5 code H0 of n-1 cols, then pick h0 at EXACT distance 4 in H0 (so full code has d == 5 AND w_0 == 5!!)!
// Wait: picking h0 at distance 4 in H0 keeps d >= 5 iff H0 has d >= 5!!
// CHECK THAT: any codeword containing h0 has weight >= 1 + d_{H0}(h0) = 5! Any codeword NOT containing h0 is in H0, so weight >= d(H0) >= 5!
// SO EVERY SINGLE SAMPLE GUARANTEES EXACT d(C) = 5 AND w_0 = 5!!
void probe_exact_d5_w0_5() {
    std::cout << "=== EXACT d(C)=5, w_0=5 UNACCEPTABLE PROBE ===\n";
    std::mt19937_64 rng(20261201999ULL);

    for (int r : {8, 9, 10, 11, 12}) {
        BFSScratch sc;
        sc.init(r);
        std::vector<uint32_t> allowed;
        int total_codes = 0, total_R3 = 0, total_R4 = 0, total_R5 = 0, hits = 0;
        int hits_by_R[12] = {0};

        for (int n0 : {r + 2, r + 3, r + 4, r + 5, r + 6, r + 7, r + 8, r + 9, r + 10}) {
            int trials = (r <= 10) ? 2000 : (r == 11 ? 800 : 300);
            for (int t = 0; t < trials; ++t) {
                std::vector<uint32_t> cols;
                for (int i = 0; i < r; ++i) cols.push_back(1U << i);
                bool ok = true;
                for (int i = r; i < n0; ++i) {
                    sc.get_allowed(cols, -1, 3, allowed); // d(H0) >= 5!
                    if (allowed.empty()) { ok = false; break; }
                    cols.push_back(allowed[rng() % allowed.size()]);
                }
                if (!ok) continue;
                int Rs = sc.run(cols, -1);
                if (Rs < 4) continue;
                // Collect up to 20 candidates from layer[4] (exact dist 4 -> exact w_0 = 5 AND exact d(C) = 5!)
                std::vector<uint32_t> cands;
                for (size_t w = 0; w < sc.W && cands.size() < 64; ++w) {
                    uint64_t bits = sc.layers[4][w];
                    while (bits && cands.size() < 64) {
                        int b = __builtin_ctzll(bits);
                        cands.push_back((uint32_t)((w << 6) | b));
                        bits &= bits - 1;
                    }
                }
                int lim = std::min((int)cands.size(), 10);
                for (int ci = 0; ci < lim; ++ci) {
                    uint32_t h0 = cands[(ci * 7) % cands.size()];
                    ++total_codes;
                    // Compute exact R and N^(0) of H0 U {h0} directly from sc.layers!
                    int R = 0, max_ab = 0;
                    size_t hi0 = h0 >> 6;
                    uint32_t lo0 = h0 & 63U;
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
                    if (R == 3) ++total_R3;
                    else if (R == 4) ++total_R4;
                    else if (R == 5) ++total_R5;
                    int N0 = 1 + max_ab;
                    if (N0 >= 2 * R + 2) {
                        ++hits;
                        if (R < 12) {
                            if (hits_by_R[R] == 0) {
                                std::cout << "  FOUND EXACT d=5, w_0=5 UNACCEPTABLE! r=" << r
                                          << " n=" << (n0 + 1) << " R=" << R << " Rs=" << Rs
                                          << " N0=" << N0 << " (2R+1=" << (2 * R + 1) << ")\n";
                                std::cout << "    h0=0x" << std::hex << h0 << " H0:";
                                for (uint32_t c : cols) std::cout << " " << c;
                                std::cout << std::dec << "\n";
                            }
                            hits_by_R[R]++;
                        }
                    }
                }
            }
        }
        std::cout << "r=" << r << ": checked=" << total_codes << " (R3:" << total_R3
                  << " R4:" << total_R4 << " R5:" << total_R5 << ") HITS=" << hits << "\n";
    }
}

int main() {
    probe_exact_d5_w0_5();
    return 0;
}
