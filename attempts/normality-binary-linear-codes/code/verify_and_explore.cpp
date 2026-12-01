#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <random>
#include <thread>
#include <vector>

// Bit-parallel XOR permutation inside a 64-bit word
static inline uint64_t permute_xor64(uint64_t x, uint32_t m) {
    if (m & 1)  x = ((x & 0x5555555555555555ULL) << 1)  | ((x >> 1)  & 0x5555555555555555ULL);
    if (m & 2)  x = ((x & 0x3333333333333333ULL) << 2)  | ((x >> 2)  & 0x3333333333333333ULL);
    if (m & 4)  x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x >> 4)  & 0x0F0F0F0F0F0F0F0FULL);
    if (m & 8)  x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x >> 8)  & 0x00FF00FF00FF00FFULL);
    if (m & 16) x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFULL);
    if (m & 32) x = (x << 32) | (x >> 32);
    return x;
}

// Check GF(2) rank of columns (each column is uint32_t of r bits)
int gf2_rank(const std::vector<uint32_t>& cols, int skip = -1) {
    uint32_t basis[32] = {0};
    int rk = 0;
    for (int i = 0; i < (int)cols.size(); ++i) {
        if (i == skip) continue;
        uint32_t v = cols[i];
        while (v) {
            int b = 31 - __builtin_clz(v);
            if (!basis[b]) {
                basis[b] = v;
                ++rk;
                break;
            }
            v ^= basis[b];
        }
    }
    return rk;
}

struct BFSResult {
    int R;            // max distance (-1 if disconnected / not spanning F_2^r)
    int num_layers;
    std::vector<std::vector<uint64_t>> layers;
};

// Bit-parallel BFS on F_2^r (r >= 6; for r < 6 we handle with single word)
BFSResult run_bfs(int r, const std::vector<uint32_t>& cols, int skip = -1) {
    const size_t V = 1ULL << r;
    const size_t W = (r >= 6) ? (V >> 6) : 1;
    const uint64_t last_mask = (r >= 6) ? ~0ULL : ((1ULL << V) - 1);

    std::vector<uint64_t> visited(W, 0);
    std::vector<uint64_t> frontier(W, 0);
    visited[0] = 1ULL;
    frontier[0] = 1ULL;
    size_t total_visited = 1;

    BFSResult res;
    res.layers.push_back(frontier);

    std::vector<uint64_t> next_f(W, 0);

    // Filter out zero columns and duplicates for speed
    std::vector<uint32_t> gens;
    gens.reserve(cols.size());
    for (int i = 0; i < (int)cols.size(); ++i) {
        if (i == skip) continue;
        if (cols[i] != 0) gens.push_back(cols[i]);
    }
    std::sort(gens.begin(), gens.end());
    gens.erase(std::unique(gens.begin(), gens.end()), gens.end());

    while (total_visited < V) {
        std::fill(next_f.begin(), next_f.end(), 0ULL);
        for (uint32_t h : gens) {
            uint32_t lo = h & 63U;
            size_t hi = h >> 6;
            for (size_t w = 0; w < W; ++w) {
                uint64_t fw = frontier[w];
                if (fw) {
                    next_f[w ^ hi] |= permute_xor64(fw, lo);
                }
            }
        }
        size_t added = 0;
        for (size_t w = 0; w < W; ++w) {
            uint64_t nf = (next_f[w] & ~visited[w]) & last_mask;
            next_f[w] = nf;
            if (nf) {
                visited[w] |= nf;
                added += __builtin_popcountll(nf);
            }
        }
        if (added == 0) {
            res.R = -1;
            res.num_layers = (int)res.layers.size();
            return res;
        }
        total_visited += added;
        res.layers.push_back(next_f);
        frontier.swap(next_f);
    }
    res.R = (int)res.layers.size() - 1;
    res.num_layers = (int)res.layers.size();
    return res;
}

// Compute exact N^(i) given shortened BFSResult and column h_i
int compute_norm_from_bfs(int r, const BFSResult& bfs, uint32_t hi_col) {
    if (bfs.R < 0) return -1; // infinity (coloop)
    const size_t W = (r >= 6) ? (1ULL << (r - 6)) : 1;
    uint32_t lo = hi_col & 63U;
    size_t hi = hi_col >> 6;
    int Rshort = bfs.R;
    for (int sum = 2 * Rshort; sum >= 0; --sum) {
        int a_min = std::max(0, sum - Rshort);
        int a_max = std::min(Rshort, sum / 2);
        for (int a = a_min; a <= a_max; ++a) {
            int b = sum - a;
            const auto& La = bfs.layers[a];
            const auto& Lb = bfs.layers[b];
            for (size_t w = 0; w < W; ++w) {
                uint64_t wa = La[w];
                if (wa) {
                    if (wa & permute_xor64(Lb[w ^ hi], lo)) {
                        return 1 + sum;
                    }
                }
            }
        }
    }
    return 1;
}

// Brute-force verification for small n <= 14
void verify_against_bruteforce() {
    std::mt19937 rng(42);
    int tested = 0;
    for (int n = 3; n <= 11; ++n) {
        for (int r = 1; r <= n - 1; ++r) {
            for (int trial = 0; trial < 15; ++trial) {
                std::vector<uint32_t> cols(n);
                for (int i = 0; i < n; ++i) cols[i] = rng() & ((1U << r) - 1);
                if (gf2_rank(cols) != r) continue;

                // Enumerate all codewords of C (x in 0..2^n - 1 with Hx = 0)
                std::vector<uint32_t> codewords;
                for (uint32_t x = 0; x < (1U << n); ++x) {
                    uint32_t syn = 0;
                    for (int i = 0; i < n; ++i)
                        if ((x >> i) & 1) syn ^= cols[i];
                    if (syn == 0) codewords.push_back(x);
                }

                // Brute force R and N^(i)
                int R_bf = 0;
                std::vector<int> N_bf(n, 0);
                std::vector<bool> has_one(n, false);
                for (uint32_t c : codewords)
                    for (int i = 0; i < n; ++i)
                        if ((c >> i) & 1) has_one[i] = true;

                for (uint32_t x = 0; x < (1U << n); ++x) {
                    int dmin = n + 1;
                    for (uint32_t c : codewords) {
                        int d = __builtin_popcount(x ^ c);
                        if (d < dmin) dmin = d;
                    }
                    if (dmin > R_bf) R_bf = dmin;
                    for (int i = 0; i < n; ++i) {
                        if (!has_one[i]) continue;
                        int d0 = n + 1, d1 = n + 1;
                        for (uint32_t c : codewords) {
                            int d = __builtin_popcount(x ^ c);
                            if ((c >> i) & 1) { if (d < d1) d1 = d; }
                            else              { if (d < d0) d0 = d; }
                        }
                        if (d0 + d1 > N_bf[i]) N_bf[i] = d0 + d1;
                    }
                }

                // Compare with syndrome-space bit-parallel BFS
                auto full_bfs = run_bfs(r, cols);
                assert(full_bfs.R == R_bf);
                for (int i = 0; i < n; ++i) {
                    auto short_bfs = run_bfs(r, cols, i);
                    int Ni = compute_norm_from_bfs(r, short_bfs, cols[i]);
                    if (!has_one[i]) {
                        assert(Ni == -1);
                    } else {
                        assert(Ni == N_bf[i]);
                    }
                }
                ++tested;
            }
        }
    }
    std::cout << "PASSED brute-force verification on " << tested << " random linear codes (n <= 11)!\n";
}

// Benchmark speed at r = 11, 12, 13, 14
void benchmark() {
    std::mt19937 rng(123);
    for (int r : {11, 12, 13, 14}) {
        int n = r + 8;
        std::vector<uint32_t> cols(n);
        for (int i = 0; i < r; ++i) cols[i] = 1U << i;
        for (int i = r; i < n; ++i) cols[i] = 1 + (rng() % ((1U << r) - 1));
        auto t0 = std::chrono::high_resolution_clock::now();
        int iters = (r <= 12) ? 1000 : 200;
        long long checksum = 0;
        for (int it = 0; it < iters; ++it) {
            auto b = run_bfs(r, cols);
            checksum += b.R;
        }
        auto t1 = std::chrono::high_resolution_clock::now();
        double us = std::chrono::duration<double, std::micro>(t1 - t0).count() / iters;
        std::cout << "r=" << r << " (V=" << (1 << r) << "), n=" << n
                  << ": 1 BFS = " << us << " us (R=" << checksum / iters << ")\n";
    }
}

// Quick exploratory scan: how common are unacceptable coordinates in random codes?
void explore_unacceptable() {
    std::mt19937 rng(777);
    std::cout << "\n--- Exploratory scan for unacceptable coordinates (N^(i) >= 2R + 2) ---\n";
    for (int r : {8, 9, 10, 11, 12}) {
        for (int k : {5, 6, 7, 8}) {
            int n = r + k;
            int trials = (r <= 10) ? 2000 : 500;
            int valid = 0, ge_R4 = 0, has_unacc = 0, max_unacc = 0, max_excess = 0;
            for (int t = 0; t < trials; ++t) {
                std::vector<uint32_t> cols(n);
                for (int i = 0; i < r; ++i) cols[i] = 1U << i;
                for (int i = r; i < n; ++i) cols[i] = 1 + (rng() % ((1U << r) - 1));
                auto b = run_bfs(r, cols);
                if (b.R < 0) continue;
                ++valid;
                if (b.R >= 4) ++ge_R4;
                int unacc = 0;
                bool any_coloop = false;
                for (int i = 0; i < n; ++i) {
                    auto sb = run_bfs(r, cols, i);
                    if (sb.R < 0) { any_coloop = true; break; }
                    if (sb.R >= b.R + 2) {
                        int Ni = compute_norm_from_bfs(r, sb, cols[i]);
                        if (Ni >= 2 * b.R + 2) {
                            ++unacc;
                            max_excess = std::max(max_excess, Ni - (2 * b.R + 1));
                        }
                    }
                }
                if (!any_coloop) {
                    if (unacc > 0) ++has_unacc;
                    max_unacc = std::max(max_unacc, unacc);
                    if (unacc == n) {
                        std::cout << "!!! ABNORMAL CODE FOUND !!! r=" << r << " k=" << k << " R=" << b.R << "\n";
                    }
                }
            }
            if (has_unacc > 0 || r >= 11) {
                std::cout << "[n=" << n << ", k=" << k << ", r=" << r << "] trials=" << trials
                          << " R>=4:" << ge_R4 << " codes_with_unacc:" << has_unacc
                          << " max_unacc_coords:" << max_unacc << "/" << n
                          << " max_excess:" << max_excess << "\n";
            }
        }
    }
}

int main() {
    verify_against_bruteforce();
    benchmark();
    explore_unacceptable();
    return 0;
}
