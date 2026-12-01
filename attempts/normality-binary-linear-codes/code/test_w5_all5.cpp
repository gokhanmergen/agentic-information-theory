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

    int exact_norm(int Rs, uint32_t h_i, int* cnt_at_target = nullptr, int target_sum = -1) const {
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        if (cnt_at_target) *cnt_at_target = 0;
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
                if (target_sum >= 0 && sum == target_sum && cnt_at_target) {
                    *cnt_at_target = hits;
                }
                if (target_sum < 0 || sum <= target_sum) return best;
            }
        }
        return best;
    }
};

// Optimize a code with a FIXED weight-5 codeword on coordinates {0, 1, 2, 3, 4}
// (i.e., cols[4] = cols[0] ^ cols[1] ^ cols[2] ^ cols[3])
// to maximize how many of {0, 1, 2, 3, 4} are UNACCEPTABLE (N^(i) == 2R + 2)!!
void search_w5_support(int r, int n, int target_R, int budget_ms) {
    BFSScratch sc;
    sc.init(r);
    uint32_t mask = (1U << r) - 1;
    std::mt19937_64 rng(123456789ULL + r * 1009 + n * 37 + target_R * 7);

    auto eval_w5 = [&](const std::vector<uint32_t>& cols, int& R_out, int& unacc5, int& jump5, int Ns[5], int Rs5[5]) -> double {
        int R = sc.run(cols, -1);
        R_out = R;
        if (R < 0) return -1e9;
        unacc5 = 0; jump5 = 0;
        double score = 0.0;
        if (target_R > 0 && R == target_R) score += 200.0;
        else if (target_R > 0) score -= 50.0 * std::abs(R - target_R);
        else if (R >= 3) score += 100.0;

        for (int i = 0; i < 5; ++i) {
            int Rs = sc.run(cols, i);
            if (Rs < 0) return -1e9;
            Rs5[i] = Rs;
            if (Rs >= R + 2) ++jump5;
            int cnt_top = 0;
            int Ni = sc.exact_norm(Rs, cols[i], &cnt_top, 2 * R);
            Ns[i] = Ni;
            if (Ni >= 2 * R + 2) ++unacc5;
            score += 500.0 * (Ni >= 2 * R + 2 ? 1 : 0);
            score += 80.0 * (Rs >= R + 2 ? 1 : 0);
            score += 25.0 * (Ni - 2 * R);
            score += 0.2 * std::min(cnt_top, 50);
        }
        return score;
    };

    int best_u5 = -1, best_j5 = -1;
    std::vector<uint32_t> best_cols;
    int best_R = 0, best_Ns[5] = {0}, best_Rs[5] = {0};

    auto t0 = std::chrono::steady_clock::now();
    long long evals = 0;
    while (std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count() < budget_ms) {
        std::vector<uint32_t> cols(n);
        // Set cols[0..3] = 1, 2, 4, 8, cols[4] = 1^2^4^8 = 15 (guaranteed weight-5 codeword on {0..4}!)
        cols[0] = 1; cols[1] = 2; cols[2] = 4; cols[3] = 8; cols[4] = 15;
        for (int i = 5; i < r + 1 && i < n; ++i) cols[i] = 1U << (i - 1);
        for (int i = r + 1; i < n; ++i) cols[i] = 1 + (rng() % mask);

        int R, u5, j5, Ns[5], Rs5[5];
        double cur = eval_w5(cols, R, u5, j5, Ns, Rs5);
        ++evals;
        if (cur < -1e8) continue;

        double temp = 120.0;
        for (int step = 0; step < 800; ++step) {
            int idx = 5 + (rng() % (n - 5));
            uint32_t old = cols[idx];
            if (rng() & 1) cols[idx] ^= (1U << (rng() % r));
            else cols[idx] = 1 + (rng() % mask);
            if (cols[idx] == 0) cols[idx] = 1;

            int nR, nu5, nj5, nNs[5], nRs5[5];
            double nxt = eval_w5(cols, nR, nu5, nj5, nNs, nRs5);
            ++evals;
            bool acc = false;
            if (nxt > -1e8) {
                if (nxt >= cur) acc = true;
                else {
                    double p = std::exp((nxt - cur) / temp);
                    double u = (rng() >> 11) * (1.0 / 9007199254740992.0);
                    if (u < p) acc = true;
                }
            }
            if (acc) {
                cur = nxt; R = nR; u5 = nu5; j5 = nj5;
                if (u5 > best_u5 || (u5 == best_u5 && j5 > best_j5)) {
                    best_u5 = u5; best_j5 = j5; best_R = R; best_cols = cols;
                    for (int i = 0; i < 5; ++i) { best_Ns[i] = nNs[i]; best_Rs[i] = nRs5[i]; }
                }
            } else {
                cols[idx] = old;
            }
            temp = std::max(2.0, temp * 0.996);
        }
    }
    std::cout << "[r=" << r << ", n=" << n << ", targetR=" << target_R << "] evals=" << evals
              << " | BEST unacc in supp(w5): " << best_u5 << "/5 (jump2=" << best_j5 << "/5, R=" << best_R << ")"
              << " Ns=[" << best_Ns[0] << "," << best_Ns[1] << "," << best_Ns[2] << "," << best_Ns[3] << "," << best_Ns[4] << "]"
              << " Rs=[" << best_Rs[0] << "," << best_Rs[1] << "," << best_Rs[2] << "," << best_Rs[3] << "," << best_Rs[4] << "]\n";
    if (best_u5 >= 3) {
        std::cout << "  cols:";
        for (uint32_t c : best_cols) std::cout << " 0x" << std::hex << c;
        std::cout << std::dec << "\n";
    }
}

int main() {
    // First inspect the R=3 w_0=5 example from earlier!
    {
        int r = 7;
        std::vector<uint32_t> cols = {0x3a, 1, 2, 4, 8, 0x10, 0x20, 0x40, 0x51, 0x25, 0x73, 0x71, 0x58};
        BFSScratch sc; sc.init(r);
        int R = sc.run(cols, -1);
        std::cout << "Inspecting [13,6,r=7] example: R=" << R << "\n";
        for (int i = 0; i < (int)cols.size(); ++i) {
            int Rs = sc.run(cols, i);
            int Ni = sc.exact_norm(Rs, cols[i]);
            std::cout << "  i=" << i << " h=0x" << std::hex << cols[i] << std::dec
                      << " Rs=" << Rs << " N=" << Ni << (Ni >= 2 * R + 2 ? " [UNACC!]" : "") << "\n";
        }
    }
    std::cout << "\n--- Searching how many coords of a weight-5 codeword can be simultaneously UNACCEPTABLE ---\n";
    search_w5_support(7, 13, 3, 2500);
    search_w5_support(8, 13, 4, 2500);
    search_w5_support(9, 15, 4, 3000);
    search_w5_support(10, 17, 4, 3000);
    search_w5_support(10, 16, 5, 3000);
    search_w5_support(11, 19, 4, 3500);
    search_w5_support(11, 19, 5, 3500);
    search_w5_support(11, 20, 4, 3500);
    return 0;
}
