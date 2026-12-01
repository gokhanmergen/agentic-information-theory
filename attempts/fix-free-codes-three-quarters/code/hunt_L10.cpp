#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using namespace std;

// Targeted counterexample hunter for the hardest uncovered K = 3/4 profiles at L = 10
// (inspired by the two extremal families discovered in the exhaustive L = 9 verification:
//  Family A: near-bottleneck at L-1 with lambda=5,6, a_lam ~ 1/4, small a_{lam+1}, large a_{8}, a_{9}, small a_{10}
//  Family B: zero-slack tail family K_{<10} = 1/2 (all lengths <= 6), n_{10} = 256
//  Family C: random hard 4-to-7-distinct-length uncovered profiles at L = 10).

constexpr int L = 10;
constexpr int N_L = 1 << L;       // 1024
constexpr int W_L = N_L / 64;     // 16 uint64_t
constexpr int N_PREV = 1 << (L - 1); // 512
constexpr int W_PREV = N_PREV / 64;  // 8 uint64_t

using MaskL = array<uint64_t, W_L>;
using MaskP = array<uint64_t, W_PREV>;

vector<vector<MaskL>> blockL;
vector<vector<array<MaskP, L>>> blockM;

void init_tables() {
    blockL.resize(L);
    blockM.resize(L);
    for (int k = 1; k < L; ++k) {
        int sz = 1 << k;
        blockL[k].assign(sz, MaskL{});
        blockM[k].resize(sz);
        int mask_k = (1 << k) - 1;
        for (int u = 0; u < sz; ++u) {
            for (int m = 0; m < L; ++m) blockM[k][u][m].fill(0);
            for (int m = k + 1; m < L; ++m) {
                int sz_m = 1 << m;
                int sh = m - k;
                for (int x = 0; x < sz_m; ++x) {
                    if ((x >> sh) == u || (x & mask_k) == u)
                        blockM[k][u][m][x >> 6] |= (1ULL << (x & 63));
                }
            }
            int shL = L - k;
            for (int x = 0; x < N_L; ++x) {
                if ((x >> shL) == u || (x & mask_k) == u)
                    blockL[k][u][x >> 6] |= (1ULL << (x & 63));
            }
        }
    }
}

inline int popcntL(const MaskL& m) {
    int s = 0;
    for (int i = 0; i < W_L; ++i) s += __builtin_popcountll(m[i]);
    return s;
}
inline int popcntP(const MaskP& m, int len) {
    int words = ((1 << len) + 63) >> 6;
    int s = 0;
    for (int i = 0; i < words; ++i) s += __builtin_popcountll(m[i]);
    return s;
}
inline int newBlkL(const MaskL& cur, const MaskL& add) {
    int s = 0;
    for (int i = 0; i < W_L; ++i) s += __builtin_popcountll(add[i] & ~cur[i]);
    return s;
}
inline int newBlkP(const MaskP& cur, const MaskP& add, int len) {
    int words = ((1 << len) + 63) >> 6;
    int s = 0;
    for (int i = 0; i < words; ++i) s += __builtin_popcountll(add[i] & ~cur[i]);
    return s;
}
inline void orL(MaskL& d, const MaskL& s) { for (int i = 0; i < W_L; ++i) d[i] |= s[i]; }
inline void orP(MaskP& d, const MaskP& s, int len) {
    int words = ((1 << len) + 63) >> 6;
    for (int i = 0; i < words; ++i) d[i] |= s[i];
}
inline bool getP(const MaskP& m, int idx) { return (m[idx >> 6] >> (idx & 63)) & 1ULL; }

bool verify_code(const array<int, L + 1>& n, const vector<pair<int, int>>& code) {
    array<int, L + 1> cnt{};
    for (auto [k, u] : code) cnt[k]++;
    for (int k = 1; k < L; ++k) if (cnt[k] != n[k]) return false;
    for (size_t i = 0; i < code.size(); ++i) {
        for (size_t j = i + 1; j < code.size(); ++j) {
            int k1 = code[i].first, u1 = code[i].second;
            int k2 = code[j].first, u2 = code[j].second;
            if (k1 == k2) { if (u1 == u2) return false; }
            else {
                if (k1 > k2) { swap(k1, k2); swap(u1, u2); }
                if ((u2 >> (k2 - k1)) == u1 || (u2 & ((1 << k1) - 1)) == u1) return false;
            }
        }
    }
    int unblk = 0;
    for (int x = 0; x < N_L; ++x) {
        bool ok = true;
        for (auto [k, u] : code) {
            if ((x >> (L - k)) == u || (x & ((1 << k) - 1)) == u) { ok = false; break; }
        }
        if (ok) unblk++;
    }
    return unblk >= n[L];
}

// Multi-objective greedy solver (targets BOTH bottleneck length L-1 AND length L!)
bool solve_L10(const array<int, L + 1>& n, vector<pair<int, int>>& out_code) {
    mt19937 rng(20261130);
    // Find heaviest length target_m in [1..L]
    int heavy_m = L;
    int heavy_w = n[L];
    for (int m = 1; m < L; ++m) {
        if (n[m] * (1 << (L - m)) > heavy_w) {
            heavy_w = n[m] * (1 << (L - m));
            heavy_m = m;
        }
    }
    for (int strat = 0; strat < 24; ++strat) {
        MaskL curL{};
        array<MaskP, L> curM{};
        for (int m = 0; m < L; ++m) curM[m].fill(0);
        vector<pair<int, int>> code;
        bool ok = true;
        for (int k = 1; k < L && ok; ++k) {
            int need = n[k];
            if (need == 0) continue;
            int sz = 1 << k;
            vector<int> avail;
            for (int u = 0; u < sz; ++u) if (!getP(curM[k], u)) avail.push_back(u);
            if ((int)avail.size() < need) { ok = false; break; }
            vector<uint8_t> used(avail.size(), 0);
            for (int p = 0; p < need; ++p) {
                int best_i = -1, best_sc = 1e9;
                for (size_t i = 0; i < avail.size(); ++i) {
                    if (used[i]) continue;
                    int u = avail[i];
                    int sc = 0;
                    if (strat == 0) {
                        // Weighted sum of blocking at L and L-1 (if n[L-1] > 0)
                        sc = newBlkL(curL, blockL[k][u]) * (n[L] > 8 ? 2 : 1);
                        if (k < L - 1 && n[L - 1] > 0) sc += newBlkP(curM[L - 1], blockM[k][u][L - 1], L - 1) * 4;
                    } else if (strat == 1) {
                        sc = newBlkL(curL, blockL[k][u]);
                    } else if (strat == 2 && k < L - 1) {
                        sc = newBlkP(curM[L - 1], blockM[k][u][L - 1], L - 1) * 8 + newBlkL(curL, blockL[k][u]);
                    } else if (strat == 3 && k < heavy_m && heavy_m < L) {
                        sc = newBlkP(curM[heavy_m], blockM[k][u][heavy_m], heavy_m) * 8 + newBlkL(curL, blockL[k][u]);
                    } else if (strat == 4) {
                        // Quadrant Q00 -> Q01 -> Q10 -> Q11
                        int q = (k == 1) ? u : ((((u >> (k - 1)) & 1) << 1) | (u & 1));
                        sc = q * 4096 + newBlkL(curL, blockL[k][u]);
                    } else if (strat == 5) {
                        sc = __builtin_popcount(u) * 1024 + newBlkL(curL, blockL[k][u]);
                    } else {
                        int cL = newBlkL(curL, blockL[k][u]);
                        int c9 = (k < L - 1 && n[L - 1] > 0) ? newBlkP(curM[L - 1], blockM[k][u][L - 1], L - 1) : 0;
                        int wL = (strat % 3 == 0) ? 1 : 2;
                        int w9 = (strat % 3 == 1) ? 4 : 1;
                        sc = (wL * cL + w9 * c9) * 16 + (int)(rng() & 15);
                    }
                    if (sc < best_sc) { best_sc = sc; best_i = (int)i; }
                }
                used[best_i] = 1;
                int u = avail[best_i];
                code.push_back({k, u});
                orL(curL, blockL[k][u]);
                for (int m = k + 1; m < L; ++m) orP(curM[m], blockM[k][u][m], m);
            }
        }
        if (ok && N_L - popcntL(curL) >= n[L]) {
            out_code = std::move(code);
            return true;
        }
    }
    return false;
}

int main() {
    init_tables();
    auto t0 = chrono::steady_clock::now();
    int tested = 0, solved = 0, unsolved = 0;

    auto check_profile = [&](const array<int, L + 1>& n) {
        tested++;
        vector<pair<int, int>> code;
        if (solve_L10(n, code)) {
            if (!verify_code(n, code)) { cerr << "BUG!\n"; exit(1); }
            solved++;
        } else {
            unsolved++;
            cout << "UNSOLVED BY HEURISTICS at L=10: [";
            for (int i = 1; i <= L; ++i) cout << n[i] << (i == L ? "]\n" : ", ");
        }
    };

    // Family A: near-L-1 bottleneck at L=10 (analogous to the 4 hardest L=9 profiles!)
    // lambda=6, n6=16 (a6=1/4), n7 in 1..6, n8 in 45..70, n9 determined so n10 in {1, 2, 4}
    for (int n6 : {15, 16, 17}) {
        for (int n7 = 1; n7 <= 6; ++n7) {
            for (int n8 = 50; n8 <= 70; n8 += 2) {
                for (int n10 : {1, 2, 4}) {
                    int rem = 768 - n6 * 16 - n7 * 8 - n8 * 4 - n10;
                    if (rem > 0 && (rem % 2 == 0)) {
                        int n9 = rem / 2;
                        array<int, L + 1> n{};
                        n[6] = n6; n[7] = n7; n[8] = n8; n[9] = n9; n[10] = n10;
                        check_profile(n);
                    }
                }
            }
        }
    }

    // Family B: ALL profiles with K_{<10} = 1/2 concentrated on lengths 2..6 (n7=n8=n9=0, n10=256)!
    // (For L=10, lengths <= 6 with K_{<10} = 1/2 -> sum_{i=2}^6 n_i 2^{6-i} = 32)
    for (int n2 = 0; n2 <= 1; ++n2) {
        for (int n3 = 0; n3 <= 3; ++n3) {
            for (int n4 = 0; n4 <= 7; ++n4) {
                for (int n5 = 0; n5 <= 15; ++n5) {
                    int used = n2 * 16 + n3 * 8 + n4 * 4 + n5 * 2;
                    if (used > 32) continue;
                    int n6 = 32 - used;
                    if (n6 == 0) continue; // focus on max_prev == 6 (2*6 - 2 = 10!)
                    int distinct = (n2 > 0) + (n3 > 0) + (n4 > 0) + (n5 > 0) + (n6 > 0) + 1;
                    if (distinct < 4) continue;
                    array<int, L + 1> n{};
                    n[2] = n2; n[3] = n3; n[4] = n4; n[5] = n5; n[6] = n6; n[10] = 256;
                    check_profile(n);
                }
            }
        }
    }

    // Family C: 2,000 random hard uncovered K=3/4 profiles at L=10 (lambda in {3,4,5,6}, >= 4 distinct lengths)
    mt19937 rng(987654321);
    for (int it = 0; it < 2000; ++it) {
        array<int, L + 1> n{};
        int rem = 768;
        int lam = 3 + (it % 4);
        for (int k = lam; k < L; ++k) {
            int w = 1 << (L - k);
            int max_c = min(rem / w, (k == lam) ? (383 / w) : (rem / w));
            if (max_c <= 0) continue;
            // Bias toward substantial weights
            int c = rng() % (min(max_c, (rem / 2) / w + 1) + 1);
            n[k] = c;
            rem -= c * w;
        }
        if (rem <= 0) continue;
        n[L] = rem;
        int d = 0;
        for (int k = 1; k <= L; ++k) if (n[k] > 0) d++;
        if (d >= 4) check_profile(n);
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "=== TARGETED L = 10 HARD-PROFILE HUNT ===\n";
    cout << "Time: " << sec << " s\n";
    cout << "Tested hard uncovered K=3/4 profiles: " << tested << "\n";
    cout << "Solved & independently verified:      " << solved << "\n";
    cout << "Unsolved:                             " << unsolved << "\n";
    return 0;
}
