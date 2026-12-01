#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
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

    int exact_norm(int Rs, uint32_t h_i) const {
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        for (int sum = 2 * Rs; sum >= 0; --sum) {
            int a_min = std::max(0, sum - Rs);
            int a_max = std::min(Rs, sum / 2);
            for (int a = a_min; a <= a_max; ++a) {
                int b = sum - a;
                for (size_t w = 0; w < W; ++w) {
                    uint64_t wa = layers[a][w];
                    if (wa && (wa & permute_xor64(layers[b][w ^ hi_i], lo_i))) return 1 + sum;
                }
            }
        }
        return 1;
    }

    int dist_of(int Rs, uint32_t s) const {
        size_t w = s >> 6;
        uint64_t bit = 1ULL << (s & 63U);
        for (int d = 0; d <= Rs; ++d)
            if (layers[d][w] & bit) return d;
        return -1;
    }
};

// Companion matrix of x^4 + x^3 + x^2 + x + 1 on 4 bits:
// bit0 -> bit1, bit1 -> bit2, bit2 -> bit3, bit3 -> bit0^bit1^bit2^bit3
static inline uint32_t apply_T4(uint32_t x) {
    uint32_t b3 = (x >> 3) & 1;
    uint32_t y = (x << 1) & 15;
    if (b3) y ^= 15;
    return y;
}

static inline uint32_t apply_T5_vec(uint32_t v, int num_blocks) {
    uint32_t out = v & ~((1U << (4 * num_blocks)) - 1); // fixed bits unchanged
    for (int b = 0; b < num_blocks; ++b) {
        uint32_t chunk = (v >> (4 * b)) & 15;
        out |= apply_T4(chunk) << (4 * b);
    }
    return out;
}

// Test Z_2-symmetric codes with weight-5 codeword {0, 1, 2, 3, 4} where involution swaps 0 <-> 1, fixes 2, 3, 4!
// So N^(0) == N^(1) ALWAYS! If N^(0) == 2R + 2, we IMMEDIATELY get 2/5 unacceptable!
void test_z2_w5(int r, int n_pairs, int n_fixed, int trials) {
    // Involution S swaps bit 0 <-> bit 1 (and optionally bit 4 <-> bit 5, etc.)
    // Wait: let S swap bit (2j) <-> bit (2j+1) for j = 0 .. swap_pairs-1, fix remaining bits!
    // Put h0 = 1 (bit0), h1 = 2 (bit1) -> S(h0)=h1!
    // Put h2 = 4 (fixed), h3 = 8 (fixed), h4 = 1^2^4^8 = 15 (S(15)=15 fixed!)
    // Remaining columns: n_pairs pairs (v, S(v)) and n_fixed fixed columns (S(v)=v)!
    int swap_pairs = std::min(3, (r - 2) / 2); // swap (0,1), (4,5), (6,7) ...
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

    BFSScratch sc;
    sc.init(r);
    std::mt19937_64 rng(424242 + r * 99 + n_pairs * 7 + n_fixed);
    uint32_t mask = (1U << r) - 1;
    int hits_2of5 = 0, hits_jump2 = 0, max_u5 = 0;

    for (int t = 0; t < trials; ++t) {
        std::vector<uint32_t> cols = {1, 2, 4, 8, 15};
        for (int p = 0; p < n_pairs; ++p) {
            uint32_t v = 1 + (rng() % mask);
            uint32_t sv = apply_S(v);
            if (sv == v) continue;
            cols.push_back(v);
            cols.push_back(sv);
        }
        for (int f = 0; f < n_fixed; ++f) {
            uint32_t v = 1 + (rng() % mask);
            // project to S-invariant: force swapped bit pairs equal!
            if (((v >> 0) & 1) != ((v >> 1) & 1)) v ^= 2;
            for (int p = 1; p < swap_pairs; ++p) {
                int a = 2 + 2 * p, b = 3 + 2 * p;
                if (((v >> a) & 1) != ((v >> b) & 1)) v ^= (1U << b);
            }
            if (v) cols.push_back(v);
        }
        int R = sc.run(cols, -1);
        if (R < 3) continue;
        int R0 = sc.run(cols, 0);
        if (R0 < 0) continue;
        if (R0 >= R + 2) {
            ++hits_jump2;
            int N0 = sc.exact_norm(R0, cols[0]);
            if (N0 >= 2 * R + 2) {
                ++hits_2of5;
                int w0 = sc.dist_of(R0, cols[0]) + 1;
                // Check all 5 coords!
                int u5 = 0;
                int Ns[5];
                for (int i = 0; i < 5; ++i) {
                    int Ri = sc.run(cols, i);
                    Ns[i] = sc.exact_norm(Ri, cols[i]);
                    if (Ns[i] >= 2 * R + 2) ++u5;
                }
                if (u5 > max_u5) {
                    max_u5 = u5;
                    std::cout << "  [Z2 HIT!] r=" << r << " n=" << cols.size() << " R=" << R
                              << " w0=" << w0 << " u5=" << u5 << "/5 Ns=["
                              << Ns[0] << "," << Ns[1] << "," << Ns[2] << "," << Ns[3] << "," << Ns[4] << "]\n";
                }
            }
        }
    }
    std::cout << "Z2-w5 r=" << r << " (pairs=" << n_pairs << ", fixed=" << n_fixed << ", trials=" << trials
              << "): jump2=" << hits_jump2 << " hits_2of5=" << hits_2of5 << " max_u5=" << max_u5 << "/5\n";
}

// Test Z_5-symmetric codes with weight-5 codeword {0, 1, 2, 3, 4} = orbit of v0 (so ALL 5 coords equivalent!)
void test_z5_w5(int num_blocks, int n_fixed_bits, int extra_orbits, int fixed_cols, int trials) {
    int r = 4 * num_blocks + n_fixed_bits;
    BFSScratch sc;
    sc.init(r);
    std::mt19937_64 rng(777777 + r * 131 + extra_orbits * 19 + fixed_cols * 3);
    uint32_t mask = (1U << r) - 1;
    int hits_5of5 = 0, hits_jump2 = 0, valid = 0, abnormal = 0;

    for (int t = 0; t < trials; ++t) {
        std::vector<uint32_t> cols;
        // Orbit 0: v0 = 1 (in block 0, 0 in fixed bits -> sum of 5-orbit is 0 -> weight-5 codeword!)
        uint32_t cur = 1;
        for (int j = 0; j < 5; ++j) {
            cols.push_back(cur);
            cur = apply_T5_vec(cur, num_blocks);
        }
        assert(cur == 1);
        for (int o = 0; o < extra_orbits; ++o) {
            uint32_t v = 1 + (rng() % mask);
            if (apply_T5_vec(v, num_blocks) == v) continue;
            uint32_t c = v;
            for (int j = 0; j < 5; ++j) {
                cols.push_back(c);
                c = apply_T5_vec(c, num_blocks);
            }
        }
        uint32_t fixed_mask = ((1U << n_fixed_bits) - 1) << (4 * num_blocks);
        for (int f = 0; f < fixed_cols; ++f) {
            if (fixed_mask == 0) break;
            uint32_t v = (rng() & fixed_mask);
            if (v) cols.push_back(v);
        }
        int R = sc.run(cols, -1);
        if (R < 3) continue;
        ++valid;
        int R0 = sc.run(cols, 0);
        if (R0 < 0) continue;
        if (R0 >= R + 2) {
            ++hits_jump2;
            int N0 = sc.exact_norm(R0, cols[0]);
            if (N0 >= 2 * R + 2) {
                ++hits_5of5;
                int w0 = sc.dist_of(R0, cols[0]) + 1;
                // Check ALL orbits for full abnormality!
                bool all_unacc = true;
                for (size_t i = 5; i < cols.size(); i += 5) {
                    int Ri = sc.run(cols, (int)i);
                    if (Ri < 0) { all_unacc = false; break; }
                    if (Ri < R + 2 || sc.exact_norm(Ri, cols[i]) < 2 * R + 2) {
                        all_unacc = false; break;
                    }
                }
                if (all_unacc) ++abnormal;
                std::cout << "  [Z5 HIT!! 5/5 UNACC!!] r=" << r << " n=" << cols.size() << " R=" << R
                          << " R0=" << R0 << " N0=" << N0 << " w0=" << w0
                          << (all_unacc ? " !!! ABNORMAL CODE !!!" : "") << "\n";
            }
        }
    }
    std::cout << "Z5-w5 r=" << r << " (blk=" << num_blocks << ", fix=" << n_fixed_bits
              << ", orb=" << (1 + extra_orbits) << ", valid=" << valid
              << "): jump2=" << hits_jump2 << " hits_5of5=" << hits_5of5 << " ABNORMAL=" << abnormal << "\n";
}

int main() {
    std::cout << "=== TESTING Z2-SYMMETRIC WEIGHT-5 CODEWORDS (AUTOMATIC 2/5 IF HIT!) ===\n";
    test_z2_w5(7, 3, 2, 20000);
    test_z2_w5(8, 3, 3, 20000);
    test_z2_w5(8, 4, 2, 20000);
    test_z2_w5(9, 4, 3, 10000);
    test_z2_w5(9, 5, 2, 10000);
    test_z2_w5(10, 5, 3, 5000);
    test_z2_w5(11, 6, 3, 3000);

    std::cout << "\n=== TESTING Z5-SYMMETRIC WEIGHT-5 CODEWORDS (AUTOMATIC 5/5 IF HIT!) ===\n";
    test_z5_w5(2, 0, 2, 0, 30000); // r=8, n=15
    test_z5_w5(2, 1, 2, 1, 20000); // r=9, n=16
    test_z5_w5(2, 2, 2, 2, 15000); // r=10, n=17
    test_z5_w5(2, 3, 3, 2, 5000);  // r=11, n=22
    test_z5_w5(3, 0, 2, 0, 5000);  // r=12, n=15
    test_z5_w5(3, 0, 3, 0, 5000);  // r=12, n=20
    test_z5_w5(3, 0, 4, 0, 3000);  // r=12, n=25
    test_z5_w5(3, 1, 3, 1, 2000);  // r=13, n=21
    return 0;
}
