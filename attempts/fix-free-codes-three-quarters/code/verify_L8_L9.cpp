#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

// Exact fix-free code verifier and counterexample hunter for K = 3/4 up to L <= 10.
// Word of length l is represented by integer u in [0, 2^l - 1], MSB = first bit, LSB = last bit.
// Word (k, u) is prefix of (l, x) (k < l) iff (x >> (l - k)) == u.
// Word (k, u) is suffix of (l, x) (k < l) iff (x & ((1 << k) - 1)) == u.

template <int L>
struct Solver {
    static constexpr int N_L = 1 << L;
    static constexpr int W_L = (N_L + 63) / 64; // number of uint64_t words for length L
    static constexpr int N_PREV = 1 << (L - 1);
    static constexpr int W_PREV = (N_PREV + 63) / 64;
    static constexpr int TARGET_K = 3 * (1 << (L - 2)); // 3/4 * 2^L

    using MaskL = array<uint64_t, W_L>;
    using MaskPrev = array<uint64_t, W_PREV>;

    // Precomputed blocking masks:
    // For each length k in 1..L-1 and word u in 0..2^k-1:
    // blockAt[k][u][m] is mask of words of length m (k < m <= L) blocked by (k, u).
    // For m < L, stored in MaskPrev (only low 2^m bits used).
    // For m == L, stored in MaskL.
    vector<vector<MaskL>> blockL;
    vector<vector<array<MaskPrev, L>>> blockM;

    // Fast 4-element list for length L-1 blocking at length L:
    // A word u of length L-1 blocks at most 4 words at length L:
    // prefix: (u<<1), (u<<1)|1
    // suffix: u, u | (1<<(L-1))
    vector<array<uint16_t, 4>> fastBlockL1;

    // Stats
    uint64_t total_profiles = 0;
    uint64_t uncovered_profiles = 0;
    uint64_t solved_fast_tree = 0;
    uint64_t solved_fallback = 0;
    uint64_t solved_exact_bb = 0;
    uint64_t unsat_count = 0;
    uint64_t verified_count = 0;

    // Track tightest profiles (smallest slack = best_unblocked_L - n_L)
    int min_slack_uncovered = 1e9;
    vector<array<int, L + 1>> tightest_profiles;

    Solver() {
        blockL.resize(L);
        blockM.resize(L);
        for (int k = 1; k < L; ++k) {
            int sz = 1 << k;
            blockL[k].assign(sz, MaskL{});
            blockM[k].resize(sz);
            for (int u = 0; u < sz; ++u) {
                for (int m = 0; m < L; ++m) blockM[k][u][m].fill(0);
                // Fill m = k+1 .. L-1
                int mask_k = (1 << k) - 1;
                for (int m = k + 1; m < L; ++m) {
                    int sz_m = 1 << m;
                    int sh = m - k;
                    for (int x = 0; x < sz_m; ++x) {
                        if ((x >> sh) == u || (x & mask_k) == u) {
                            blockM[k][u][m][x >> 6] |= (1ULL << (x & 63));
                        }
                    }
                }
                // Fill m = L
                int shL = L - k;
                for (int x = 0; x < N_L; ++x) {
                    if ((x >> shL) == u || (x & mask_k) == u) {
                        blockL[k][u][x >> 6] |= (1ULL << (x & 63));
                    }
                }
            }
        }
        fastBlockL1.resize(1 << (L - 1));
        for (int u = 0; u < (1 << (L - 1)); ++u) {
            fastBlockL1[u] = {
                static_cast<uint16_t>(u << 1),
                static_cast<uint16_t>((u << 1) | 1),
                static_cast<uint16_t>(u),
                static_cast<uint16_t>(u | (1 << (L - 1)))
            };
        }
    }

    static inline int popcntL(const MaskL& m) {
        int s = 0;
        for (int i = 0; i < W_L; ++i) s += __builtin_popcountll(m[i]);
        return s;
    }

    static inline void orL(MaskL& dst, const MaskL& src) {
        for (int i = 0; i < W_L; ++i) dst[i] |= src[i];
    }

    static inline int newBlockedCountL(const MaskL& cur, const MaskL& add) {
        int s = 0;
        for (int i = 0; i < W_L; ++i) s += __builtin_popcountll(add[i] & ~cur[i]);
        return s;
    }

    static inline void orPrev(MaskPrev& dst, const MaskPrev& src, int m) {
        int words = ((1 << m) + 63) >> 6;
        for (int i = 0; i < words; ++i) dst[i] |= src[i];
    }

    static inline bool getBitPrev(const MaskPrev& m, int idx) {
        return (m[idx >> 6] >> (idx & 63)) & 1ULL;
    }

    static inline bool getBitL(const MaskL& m, int idx) {
        return (m[idx >> 6] >> (idx & 63)) & 1ULL;
    }

    static inline void setBitL(MaskL& m, int idx) {
        m[idx >> 6] |= (1ULL << (idx & 63));
    }

    // Independent from-scratch verifier for a code C_{<L}
    bool verify_code(const array<int, L + 1>& n, const vector<pair<int, int>>& code) const {
        array<int, L + 1> cnt{};
        for (auto [k, u] : code) {
            if (k < 1 || k >= L || u < 0 || u >= (1 << k)) return false;
            cnt[k]++;
        }
        for (int k = 1; k < L; ++k) {
            if (cnt[k] != n[k]) return false;
        }
        // Check pairwise fix-free among code
        for (size_t i = 0; i < code.size(); ++i) {
            for (size_t j = i + 1; j < code.size(); ++j) {
                int k1 = code[i].first, u1 = code[i].second;
                int k2 = code[j].first, u2 = code[j].second;
                if (k1 == k2) {
                    if (u1 == u2) return false;
                } else {
                    if (k1 > k2) { swap(k1, k2); swap(u1, u2); }
                    if ((u2 >> (k2 - k1)) == u1) return false;
                    if ((u2 & ((1 << k1) - 1)) == u1) return false;
                }
            }
        }
        // Count unblocked at L directly
        int unblocked = 0;
        for (int x = 0; x < N_L; ++x) {
            bool ok = true;
            for (auto [k, u] : code) {
                if ((x >> (L - k)) == u || (x & ((1 << k) - 1)) == u) {
                    ok = false;
                    break;
                }
            }
            if (ok) unblocked++;
        }
        return unblocked >= n[L];
    }

    bool is_uncovered(const array<int, L + 1>& n) const {
        if (n[1] >= 1) return false; // Yekhanin 2004
        int distinct = 0;
        int lam = 0;
        int max_mult_lt_L = 0;
        for (int i = 1; i <= L; ++i) {
            if (n[i] > 0) {
                distinct++;
                if (lam == 0) lam = i;
                if (i < L) max_mult_lt_L = max(max_mult_lt_L, n[i]);
            }
        }
        if (distinct <= 3) return false; // Congero-Zeger 2023
        int sum_lp1 = n[lam] * (1 << (L - lam));
        if (lam + 1 <= L) sum_lp1 += n[lam + 1] * (1 << (L - (lam + 1)));
        if (sum_lp1 >= (1 << (L - 1))) return false; // Yekhanin 2001 / Schnettler 2007
        if (max_mult_lt_L <= 2) return false; // Kukorelly-Zeger 2005
        if (lam >= 2 && max_mult_lt_L <= (1 << (lam - 2))) return false; // Kukorelly-Zeger 2005
        return true;
    }

    // Reverse bits of u of length k
    static inline int revBits(int u, int k) {
        int r = 0;
        for (int i = 0; i < k; ++i) {
            r = (r << 1) | ((u >> i) & 1);
        }
        return r;
    }

    // Fallback multi-strategy constructive solver for a single profile n[1..L]
    bool solve_fallback(const array<int, L + 1>& n, vector<pair<int, int>>& out_code, int& best_unblk) {
        // Strategies:
        // 0: greedy min new blocked at L (lex tie-break)
        // 1: greedy min new blocked at L (quadrant Q00 -> Q01 -> Q10 -> Q11 tie-break)
        // 2: reversal-symmetric greedy min new blocked at L
        // 3: lex-smallest greedy
        // 4..23: randomized min-blocked-at-L greedy (break ties randomly, or noisy cost)
        mt19937 rng(1234567);

        for (int strat = 0; strat < 30; ++strat) {
            MaskL curL{};
            array<MaskPrev, L> curM{};
            for (int m = 0; m < L; ++m) curM[m].fill(0);
            vector<pair<int, int>> code;
            bool ok = true;

            for (int k = 1; k < L && ok; ++k) {
                int need = n[k];
                if (need == 0) continue;
                int sz = 1 << k;
                vector<int> avail;
                avail.reserve(sz);
                for (int u = 0; u < sz; ++u) {
                    if (!getBitPrev(curM[k], u)) avail.push_back(u);
                }
                if ((int)avail.size() < need) { ok = false; break; }

                if (strat == 3) {
                    // pure lex-smallest
                    for (int t = 0; t < need; ++t) {
                        int u = avail[t];
                        code.push_back({k, u});
                        orL(curL, blockL[k][u]);
                        for (int m = k + 1; m < L; ++m) orPrev(curM[m], blockM[k][u][m], m);
                    }
                    continue;
                }

                // Quadrant priority for strat == 1
                auto quad_rank = [&](int u, int len) {
                    if (len == 1) return u;
                    int first = (u >> (len - 1)) & 1;
                    int last = u & 1;
                    return (first << 1) | last; // 00=0, 01=1, 10=2, 11=3
                };

                vector<bool> used(avail.size(), false);
                int picked = 0;
                while (picked < need) {
                    int best_idx = -1;
                    int best_score = 1e9;
                    for (size_t i = 0; i < avail.size(); ++i) {
                        if (used[i]) continue;
                        int u = avail[i];
                        int cost = newBlockedCountL(curL, blockL[k][u]);
                        int score = cost * 16;
                        if (strat == 1) {
                            score = quad_rank(u, k) * 4096 + cost;
                        } else if (strat == 2) {
                            // Prefer palindromes or pairs (u, rev(u))
                            int ru = revBits(u, k);
                            score = cost * 4 + (ru == u ? 0 : 1);
                        } else if (strat >= 4 && strat < 16) {
                            score = cost * 16 + (int)(rng() & 15);
                        } else if (strat >= 16) {
                            // Prefer small Hamming weight + low cost
                            score = cost * 16 + __builtin_popcount(u) * 2 + (int)(rng() & 3);
                        }
                        if (score < best_score) {
                            best_score = score;
                            best_idx = (int)i;
                        }
                    }
                    int u = avail[best_idx];
                    used[best_idx] = true;
                    code.push_back({k, u});
                    picked++;
                    orL(curL, blockL[k][u]);
                    for (int m = k + 1; m < L; ++m) orPrev(curM[m], blockM[k][u][m], m);

                    // For strat == 2, also try adding rev(u) immediately if available and needed
                    if (strat == 2 && picked < need) {
                        int ru = revBits(u, k);
                        if (ru != u) {
                            auto it = lower_bound(avail.begin(), avail.end(), ru);
                            if (it != avail.end() && *it == ru) {
                                size_t ridx = it - avail.begin();
                                if (!used[ridx]) {
                                    used[ridx] = true;
                                    code.push_back({k, ru});
                                    picked++;
                                    orL(curL, blockL[k][ru]);
                                    for (int m = k + 1; m < L; ++m) orPrev(curM[m], blockM[k][ru][m], m);
                                }
                            }
                        }
                    }
                }
            }
            if (ok) {
                int unblk = N_L - popcntL(curL);
                if (unblk > best_unblk) best_unblk = unblk;
                if (unblk >= n[L]) {
                    out_code = std::move(code);
                    return true;
                }
            }
        }
        return false;
    }

    // Exact branch-and-bound solver (complete, sound, exhaustive!)
    struct BBState {
        const Solver* S;
        array<int, L + 1> n;
        vector<pair<int, int>> cur_code;
        vector<pair<int, int>> sol_code;
        uint64_t nodes = 0;
        bool found = false;

        void dfs(int k, int rem_at_k, int min_u, const MaskL& curL, const array<MaskPrev, L>& curM) {
            if (found) return;
            nodes++;
            while (k < L && rem_at_k == 0) {
                k++;
                min_u = 0;
                if (k < L) rem_at_k = n[k];
            }
            int unblkL = N_L - popcntL(curL);
            if (k == L) {
                if (unblkL >= n[L]) {
                    sol_code = cur_code;
                    found = true;
                }
                return;
            }
            // Pruning 1: unblocked at L must be at least n[L] + rem_kraft_below_L?
            // Wait: each remaining codeword of length j < L blocks AT LEAST 1 word at L (in fact >= 2^{L-j} as prefix,
            // Wait: some of those might already be blocked! Actually NO: an unblocked word u of length j < L
            // has NO prefix in C_{<j}, wait could all its extensions at L be suffix-blocked? In theory yes!
            // So the ONLY 100% sound lower bound on future blocking at L is 0, i.e., unblkL >= n[L]!
            if (unblkL < n[L]) return;

            // Pruning 2: count available words at length k with u >= min_u
            int sz = 1 << k;
            vector<pair<int, int>> cands; // (new_blocked_L, u)
            for (int u = min_u; u < sz; ++u) {
                if (!getBitPrev(curM[k], u)) {
                    int nb = newBlockedCountL(curL, S->blockL[k][u]);
                    cands.push_back({nb, u});
                }
            }
            if ((int)cands.size() < rem_at_k) return;

            // Pruning 3: for every future length m > k with n[m] > 0, available at m >= n[m]
            for (int m = k + 1; m < L; ++m) {
                if (n[m] > 0) {
                    int av = 0;
                    int szm = 1 << m;
                    for (int x = 0; x < szm; ++x) {
                        if (!getBitPrev(curM[m], x)) av++;
                    }
                    if (av < n[m]) return;
                }
            }

            // Order candidates by fewest newly blocked at L
            sort(cands.begin(), cands.end());

            // Note: to avoid duplicates among same-length words, enforce ascending u!
            // Wait: if we sort by nb, we must still enforce choosing subsets without duplicates!
            // Better: iterate by index in cands, or simply keep a vector of remaining candidates.
            // To keep exactness simple and bug-free: sort ONLY when choosing the order of trying?
            // No: if we try u = cands[i].second and pass a forbidden mask or iterate in u order?
            // Even cleaner: try cands in order of nb, and forbid earlier-tried cands[0..i-1] at level k!
            MaskPrev nextMk = curM[k];
            for (size_t i = 0; i + rem_at_k <= cands.size(); ++i) {
                int u = cands[i].second;
                MaskL nL = curL;
                orL(nL, S->blockL[k][u]);
                if (N_L - popcntL(nL) >= n[L]) {
                    array<MaskPrev, L> nM = curM;
                    nM[k] = nextMk;
                    nM[k][u >> 6] |= (1ULL << (u & 63));
                    for (int m = k + 1; m < L; ++m) {
                        orPrev(nM[m], S->blockM[k][u][m], m);
                    }
                    cur_code.push_back({k, u});
                    dfs(k, rem_at_k - 1, 0, nL, nM);
                    cur_code.pop_back();
                    if (found) return;
                }
                // Forbid u in all subsequent branches at this depth
                nextMk[u >> 6] |= (1ULL << (u & 63));
            }
        }
    };

    bool solve_exact(const array<int, L + 1>& n, vector<pair<int, int>>& out_code) {
        BBState bb;
        bb.S = this;
        bb.n = n;
        MaskL curL{};
        array<MaskPrev, L> curM{};
        for (int m = 0; m < L; ++m) curM[m].fill(0);
        bb.dfs(1, n[1], 0, curL, curM);
        if (bb.found) {
            out_code = std::move(bb.sol_code);
            return true;
        }
        return false;
    }

    // Shared prefix-tree DFS over all K = 3/4 profiles (n_1, ..., n_{L-1}, n_L)
    array<int, L + 1> cur_n{};
    vector<pair<int, int>> tree_code;

    void dfs_profiles(int k, int rem, const MaskL& curL, const array<MaskPrev, L>& curM, bool tree_valid, bool verify_all) {
        if (k == L - 1) {
            // Fast inner loop over n_{L-1} = 0 .. rem/2
            // Incrementally add best length-(L-1) word at each step!
            int max_c = rem >> 1;
            int sz = 1 << (L - 1);
            vector<uint16_t> avail;
            if (tree_valid) {
                avail.reserve(sz);
                for (int u = 0; u < sz; ++u) {
                    if (!getBitPrev(curM[L - 1], u)) avail.push_back((uint16_t)u);
                }
            }
            int av_sz = (int)avail.size();
            vector<uint8_t> used(av_sz, 0);
            MaskL workL = curL;
            int blocked_cnt = tree_valid ? popcntL(workL) : N_L;
            size_t saved_code_sz = tree_code.size();

            for (int c = 0; c <= max_c; ++c) {
                int nL = rem - (c << 1);
                bool valid_here = tree_valid && (c <= av_sz);
                if (c > 0 && valid_here) {
                    // Pick unused u in avail minimizing new blocked at L (0..4)
                    int best_i = -1;
                    int best_cost = 5;
                    for (int i = 0; i < av_sz; ++i) {
                        if (used[i]) continue;
                        auto& fb = fastBlockL1[avail[i]];
                        int cost = 0;
                        uint16_t a0 = fb[0], a1 = fb[1], a2 = fb[2], a3 = fb[3];
                        if (!getBitL(workL, a0)) cost++;
                        if (a1 != a0 && !getBitL(workL, a1)) cost++;
                        if (a2 != a0 && a2 != a1 && !getBitL(workL, a2)) cost++;
                        if (a3 != a0 && a3 != a1 && a3 != a2 && !getBitL(workL, a3)) cost++;
                        if (cost < best_cost) {
                            best_cost = cost;
                            best_i = i;
                            if (cost == 0) break;
                        }
                    }
                    used[best_i] = 1;
                    if (verify_all) tree_code.push_back({L - 1, avail[best_i]});
                    auto& fb = fastBlockL1[avail[best_i]];
                    for (int t = 0; t < 4; ++t) {
                        if (!getBitL(workL, fb[t])) {
                            setBitL(workL, fb[t]);
                            blocked_cnt++;
                        }
                    }
                }

                if (nL == 0) continue; // Only profiles with max length == L (n_L >= 1)
                cur_n[L - 1] = c;
                cur_n[L] = nL;
                total_profiles++;
                bool uncov = is_uncovered(cur_n);
                if (uncov) uncovered_profiles++;

                int unblk = N_L - blocked_cnt;
                if (valid_here && unblk >= nL) {
                    if (verify_all) {
                        if (!verify_code(cur_n, tree_code)) {
                            cerr << "INTERNAL VERIFIER BUG on fast tree!\n";
                            exit(1);
                        }
                        verified_count++;
                    }
                    solved_fast_tree++;
                    if (uncov) {
                        int slack = unblk - nL;
                        if (slack < min_slack_uncovered) {
                            min_slack_uncovered = slack;
                            tightest_profiles.clear();
                            tightest_profiles.push_back(cur_n);
                        } else if (slack == min_slack_uncovered && tightest_profiles.size() < 10) {
                            tightest_profiles.push_back(cur_n);
                        }
                    }
                } else {
                    // Fast tree failed! Run fallback suite, then exact BB!
                    vector<pair<int, int>> sol;
                    int best_u = 0;
                    if (solve_fallback(cur_n, sol, best_u)) {
                        if (!verify_code(cur_n, sol)) {
                            cerr << "INTERNAL VERIFIER BUG on fallback!\n";
                            exit(1);
                        }
                        solved_fallback++;
                        verified_count++;
                        if (uncov) {
                            int slack = best_u - nL;
                            if (slack < min_slack_uncovered) {
                                min_slack_uncovered = slack;
                                tightest_profiles.clear();
                                tightest_profiles.push_back(cur_n);
                            } else if (slack == min_slack_uncovered && tightest_profiles.size() < 10) {
                                tightest_profiles.push_back(cur_n);
                            }
                        }
                    } else if (solve_exact(cur_n, sol)) {
                        if (!verify_code(cur_n, sol)) {
                            cerr << "INTERNAL VERIFIER BUG on exact BB!\n";
                            exit(1);
                        }
                        solved_exact_bb++;
                        verified_count++;
                        cout << "  [Exact B&B solved]: [";
                        for (int i = 1; i <= L; ++i) cout << cur_n[i] << (i == L ? "]\n" : ", ");
                        cout.flush();
                    } else {
                        unsat_count++;
                        cout << "!!! COUNTEREXAMPLE FOUND AT L=" << L << " !!! Profile: ";
                        for (int i = 1; i <= L; ++i) cout << cur_n[i] << (i == L ? "\n" : " ");
                        cout.flush();
                    }
                }
            }
            tree_code.resize(saved_code_sz);
            cur_n[L - 1] = 0;
            cur_n[L] = 0;
            return;
        }

        // General level k < L - 1
        int w = 1 << (L - k);
        int max_c = rem / w;
        int sz = 1 << k;
        vector<int> avail;
        if (tree_valid) {
            avail.reserve(sz);
            for (int u = 0; u < sz; ++u) {
                if (!getBitPrev(curM[k], u)) avail.push_back(u);
            }
        }
        vector<uint8_t> used(avail.size(), 0);
        MaskL workL = curL;
        array<MaskPrev, L> workM = curM;
        size_t saved_code_sz = tree_code.size();

        for (int c = 0; c <= max_c; ++c) {
            bool valid_here = tree_valid && (c <= (int)avail.size());
            if (c > 0 && valid_here) {
                // Pick unused u in avail minimizing new blocked at L
                int best_i = -1;
                int best_cost = 1e9;
                for (size_t i = 0; i < avail.size(); ++i) {
                    if (used[i]) continue;
                    int cost = newBlockedCountL(workL, blockL[k][avail[i]]);
                    if (cost < best_cost) {
                        best_cost = cost;
                        best_i = (int)i;
                    }
                }
                used[best_i] = 1;
                int u = avail[best_i];
                if (verify_all) tree_code.push_back({k, u});
                orL(workL, blockL[k][u]);
                for (int m = k + 1; m < L; ++m) orPrev(workM[m], blockM[k][u][m], m);
            }
            cur_n[k] = c;
            dfs_profiles(k + 1, rem - c * w, workL, workM, valid_here, verify_all);
        }
        tree_code.resize(saved_code_sz);
        cur_n[k] = 0;
    }

    void run(bool verify_all = false) {
        auto t0 = chrono::steady_clock::now();
        MaskL curL{};
        array<MaskPrev, L> curM{};
        for (int m = 0; m < L; ++m) curM[m].fill(0);
        tree_code.clear();
        dfs_profiles(1, TARGET_K, curL, curM, true, verify_all);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();

        cout << "=== L = " << L << " EXHAUSTIVE K=3/4 VERIFICATION (verify_all=" << verify_all << ") ===\n";
        cout << "Time: " << sec << " s\n";
        cout << "Total K=3/4 profiles (n_L >= 1): " << total_profiles << "\n";
        cout << "Uncovered by known theorems:     " << uncovered_profiles << "\n";
        cout << "Solved by fast incremental tree: " << solved_fast_tree << "\n";
        cout << "Solved by fallback (verified):   " << solved_fallback << "\n";
        cout << "Solved by exact B&B (verified):  " << solved_exact_bb << "\n";
        cout << "Independently verified count:    " << verified_count << "\n";
        cout << "COUNTEREXAMPLES (UNSAT):         " << unsat_count << "\n";
        cout << "Min greedy slack on uncovered:   " << min_slack_uncovered << "\n";
        cout << "Sample tightest uncovered profiles:\n";
        for (auto& p : tightest_profiles) {
            cout << "  [";
            for (int i = 1; i <= L; ++i) cout << p[i] << (i == L ? "]\n" : ", ");
        }
        cout.flush();
    }
};

int main(int argc, char** argv) {
    int targetL = (argc > 1) ? stoi(argv[1]) : 8;
    bool verify_all = (argc > 2 && string(argv[2]) == "--verify-all");
    if (targetL == 7) { Solver<7> s; s.run(verify_all); }
    else if (targetL == 8) { Solver<8> s; s.run(verify_all); }
    else if (targetL == 9) { Solver<9> s; s.run(verify_all); }
    else { cerr << "Supported L: 7, 8, 9\n"; return 1; }
    return 0;
}
