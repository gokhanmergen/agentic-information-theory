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
        std::vector<size_t> hi;
        std::vector<uint32_t> lo;
        for (int i = 0; i < (int)cols.size(); ++i) {
            if (i == skip || cols[i] == 0) continue;
            hi.push_back(cols[i] >> 6);
            lo.push_back(cols[i] & 63U);
        }
        int ng = (int)hi.size();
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

    int dist_of(int Rs, uint32_t s) const {
        size_t w = s >> 6;
        uint64_t bit = 1ULL << (s & 63U);
        for (int d = 0; d <= Rs; ++d)
            if (layers[d][w] & bit) return d;
        return -1;
    }

    int exact_norm(int Rs, uint32_t h_i, int* out_a = nullptr, int* out_b = nullptr) const {
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        for (int sum = 2 * Rs; sum >= 0; --sum) {
            int a_min = std::max(0, sum - Rs);
            int a_max = std::min(Rs, sum / 2);
            for (int a = a_min; a <= a_max; ++a) {
                int b = sum - a;
                for (size_t w = 0; w < W; ++w) {
                    uint64_t wa = layers[a][w];
                    if (wa && (wa & permute_xor64(layers[b][w ^ hi_i], lo_i))) {
                        if (out_a) *out_a = a;
                        if (out_b) *out_b = b;
                        return 1 + sum;
                    }
                }
            }
        }
        return 1;
    }

    void print_joint_ab(int Rs, uint32_t h_i, int R) const {
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        std::cout << "  Joint table (a = d^{(-0)}(s), b = d^{(-0)}(s^h0)) for R=" << R << ", Rs=" << Rs << ":\n";
        std::cout << "  a\\b |";
        for (int b = 0; b <= Rs; ++b) std::cout << std::setw(7) << b;
        std::cout << "\n";
        for (int a = 0; a <= Rs; ++a) {
            bool any = false;
            std::vector<size_t> row(Rs + 1, 0);
            for (int b = a; b <= Rs; ++b) {
                size_t cnt = 0;
                for (size_t w = 0; w < W; ++w) {
                    uint64_t wa = layers[a][w];
                    if (wa) cnt += __builtin_popcountll(wa & permute_xor64(layers[b][w ^ hi_i], lo_i));
                }
                row[b] = cnt;
                if (cnt) any = true;
            }
            if (!any) continue;
            std::cout << "  " << std::setw(2) << a << "  |";
            for (int b = 0; b <= Rs; ++b) {
                if (b < a) std::cout << std::setw(7) << ".";
                else if (row[b] == 0) std::cout << std::setw(7) << "-";
                else std::cout << std::setw(7) << row[b];
            }
            std::cout << "\n";
        }
    }
};

// Probe 1: Can a single coordinate i with w_i = 5 (or w_i = 6) EVER have N^(i) = 2R + 2?
void probe_weight_k_unacceptable(int target_w) {
    std::cout << "\n=== PROBE: Does ANY binary linear code have a coordinate i with w_i=" << target_w
              << " and N^(i) >= 2R + 2? ===\n";
    std::mt19937_64 rng(20261201ULL + target_w * 999);
    int found_by_R[12] = {0};

    for (int r : {7, 8, 9, 10, 11}) {
        BFSScratch sc;
        sc.init(r);
        uint32_t mask = (1U << r) - 1;
        // Construct H_0 (n-1 columns) and pick h_0 = a syndrome at EXACT distance target_w - 1 in H_0!!
        // That GUARANTEES w_0 = target_w!
        // Then check R(H_0 U {h_0}) and N^(0)!
        for (int n0 : {r + 2, r + 3, r + 4, r + 5, r + 6, r + 7, r + 8}) {
            int trials = (r <= 9) ? 4000 : (r == 10 ? 1500 : 500);
            for (int t = 0; t < trials; ++t) {
                std::vector<uint32_t> cols(n0 + 1);
                cols[0] = 0; // placeholder for h_0
                for (int i = 0; i < r; ++i) cols[1 + i] = 1U << i;
                for (int i = r; i < n0; ++i) cols[1 + i] = 1 + (rng() % mask);
                int Rs = sc.run(cols, 0);
                if (Rs < target_w - 1) continue;
                // Sample a few syndromes s0 in layer[target_w - 1] as h_0!
                int target_d = target_w - 1;
                // Collect up to 8 candidates from layers[target_d]
                std::vector<uint32_t> cands;
                for (size_t w = 0; w < sc.W && cands.size() < 64; ++w) {
                    uint64_t bits = sc.layers[target_d][w];
                    while (bits && cands.size() < 64) {
                        int b = __builtin_ctzll(bits);
                        cands.push_back((uint32_t)((w << 6) | b));
                        bits &= bits - 1;
                    }
                }
                if (cands.empty()) continue;
                // Test up to 5 candidates!
                int lim = std::min((int)cands.size(), 5);
                for (int ci = 0; ci < lim; ++ci) {
                    uint32_t h0 = cands[(ci * 7) % cands.size()];
                    cols[0] = h0;
                    // Compute R of full code directly from layers of H_0!!
                    // d(s) = min(d_0(s), 1 + d_0(s ^ h0))!!
                    // Wait: we can compute R AND N^(0) IN ONE PASS from sc.layers!!
                    int R = 0;
                    int max_ab = 0;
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
                                // For a pair (a, b) with a <= b:
                                // d(s) = min(a, b+1) = a; d(s^h0) = min(b, a+1)!
                                int d_pair = std::max(a, std::min(b, a + 1));
                                if (d_pair > R) R = d_pair;
                                if (a + b > max_ab) max_ab = a + b;
                            }
                        }
                    }
                    int N0 = 1 + max_ab;
                    if (N0 >= 2 * R + 2) {
                        if (R < 12) {
                            if (found_by_R[R] == 0) {
                                std::cout << "  FOUND w_0=" << target_w << " UNACCEPTABLE at R=" << R
                                          << ", N0=" << N0 << " (2R+1=" << (2 * R + 1) << ")"
                                          << ", Rs=" << Rs << ", r=" << r << ", n=" << (n0 + 1) << "!\n";
                                std::cout << "    h0=0x" << std::hex << h0 << " H0:";
                                for (int j = 1; j <= n0; ++j) std::cout << " " << cols[j];
                                std::cout << std::dec << "\n";
                            }
                            found_by_R[R]++;
                        }
                    }
                }
            }
        }
    }
    std::cout << "Summary for w_0=" << target_w << " unacceptable hits by R:";
    for (int R = 1; R < 12; ++R)
        if (found_by_R[R]) std::cout << " R=" << R << ":" << found_by_R[R];
    std::cout << "\n";
}

// Probe 2: Dissect hard cyclic codes [21,7] and [31,11] and [41,21]
void dissect_cyclic(int n, int r, uint64_t g, const char* name) {
    std::cout << "\n=== DISSECTING " << name << " [n=" << n << ", k=" << (n - r) << ", r=" << r << "] ===\n";
    std::vector<uint32_t> cols(n);
    uint64_t cur = 1, top = 1ULL << r;
    for (int j = 0; j < n; ++j) {
        cols[j] = (uint32_t)cur;
        cur <<= 1;
        if (cur & top) cur ^= g;
    }
    BFSScratch sc;
    sc.init(r);
    int R = sc.run(cols, -1);
    int Rs = sc.run(cols, 0);
    int d0 = sc.dist_of(Rs, cols[0]) + 1;
    int a = 0, b = 0;
    int N0 = sc.exact_norm(Rs, cols[0], &a, &b);
    std::cout << "  R=" << R << ", R_short=" << Rs << ", w_0(min wt)=" << d0
              << ", exact N^(0)=" << N0 << " (2R+1=" << (2 * R + 1) << ", achieved at a=" << a << ", b=" << b << ")\n";
    sc.print_joint_ab(Rs, cols[0], R);
}

int main() {
    probe_weight_k_unacceptable(4); // Sanity check: MUST be 0 hits!
    probe_weight_k_unacceptable(5);
    probe_weight_k_unacceptable(6);
    dissect_cyclic(21, 14, 0x4ee3ULL, "cyclic[21,7]");
    dissect_cyclic(31, 20, 0x1b9a61ULL, "BCH/cyclic[31,11]");
    dissect_cyclic(41, 20, 0x17ce7dULL, "QR[41,21]");
    return 0;
}
