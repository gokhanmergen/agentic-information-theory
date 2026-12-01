#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <unordered_set>
#include <unordered_map>
#include <queue>
#include <functional>
#include <string>
#include <chrono>
#include <array>

using namespace std;

struct SubGroup {
    vector<uint64_t> bits;
    int order;
    int is_cyclic;
    int is_normal;
    int conj_class;
};

struct VecHash {
    size_t operator()(const vector<uint64_t>& v) const {
        size_t h = 1469598103934665603ULL;
        for (uint64_t x : v) {
            h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return h;
    }
};

struct Group {
    int n;
    int words;
    function<int(int, int)> op_fn;
    vector<int> inv;
    vector<int> gens_G;

    inline int op(int a, int b) const { return op_fn(a, b); }

    void init() {
        words = (n + 63) / 64;
        inv.assign(n, -1);
        for (int a = 0; a < n; ++a) {
            if (inv[a] != -1) continue;
            int cur = a;
            vector<int> cyc;
            cyc.push_back(0);
            while (cur != 0) {
                cyc.push_back(cur);
                cur = op(cur, a);
            }
            int m = cyc.size();
            inv[0] = 0;
            for (int i = 1; i < m; ++i) inv[cyc[i]] = cyc[m - i];
        }
        vector<uint64_t> sub(words, 0);
        sub[0] = 1ULL;
        vector<int> el = {0};
        gens_G.clear();
        for (int x = 1; x < n; ++x) {
            if (!(sub[x >> 6] & (1ULL << (x & 63)))) {
                gens_G.push_back(x);
                sub[x >> 6] |= (1ULL << (x & 63));
                el.push_back(x);
                for (size_t i = 0; i < el.size(); ++i) {
                    int u = el[i];
                    for (int g : gens_G) {
                        int v = op(u, g);
                        if (!(sub[v >> 6] & (1ULL << (v & 63)))) {
                            sub[v >> 6] |= (1ULL << (v & 63));
                            el.push_back(v);
                        }
                    }
                }
            }
        }
    }

    bool verify_sample(int trials = 3000) const {
        for (int a = 0; a < n; ++a) {
            if (op(0, a) != a || op(a, 0) != a) return false;
            if (op(a, inv[a]) != 0 || op(inv[a], a) != 0) return false;
        }
        uint64_t rng = 987654321ULL;
        auto nxt = [&]() -> int {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            return (int)(rng % n);
        };
        for (int i = 0; i < trials; ++i) {
            int a = nxt(), b = nxt(), c = nxt();
            if (op(op(a, b), c) != op(a, op(b, c))) return false;
        }
        return true;
    }

    vector<uint64_t> closure(const vector<int>& gens) const {
        vector<uint64_t> bits(words, 0);
        vector<int> elems;
        auto add = [&](int x) {
            if (!(bits[x >> 6] & (1ULL << (x & 63)))) {
                bits[x >> 6] |= (1ULL << (x & 63));
                elems.push_back(x);
            }
        };
        add(0);
        for (int g : gens) add(g);
        for (size_t i = 0; i < elems.size(); ++i) {
            int x = elems[i];
            for (int g : gens) add(op(x, g));
        }
        return bits;
    }

    int popcount(const vector<uint64_t>& b) const {
        int c = 0;
        for (uint64_t x : b) c += __builtin_popcountll(x);
        return c;
    }

    inline int inter_size(const vector<uint64_t>& a, const vector<uint64_t>& b) const {
        int c = 0;
        const uint64_t* pa = a.data();
        const uint64_t* pb = b.data();
        for (int i = 0; i < words; ++i) c += __builtin_popcountll(pa[i] & pb[i]);
        return c;
    }

    inline int inter3_size(const vector<uint64_t>& a, const vector<uint64_t>& b, const vector<uint64_t>& c) const {
        int cnt = 0;
        const uint64_t* pa = a.data();
        const uint64_t* pb = b.data();
        const uint64_t* pc = c.data();
        for (int i = 0; i < words; ++i) cnt += __builtin_popcountll(pa[i] & pb[i] & pc[i]);
        return cnt;
    }

    vector<uint64_t> conjugate(const vector<uint64_t>& b, int g) const {
        vector<uint64_t> res(words, 0);
        int gi = inv[g];
        for (int w = 0; w < words; ++w) {
            uint64_t m = b[w];
            while (m) {
                int bit = __builtin_ctzll(m);
                int x = (w << 6) | bit;
                int y = op(op(g, x), gi);
                res[y >> 6] |= (1ULL << (y & 63));
                m &= m - 1;
            }
        }
        return res;
    }

    vector<SubGroup> enumerate_subgroups(int max_subs, bool& truncated) const {
        truncated = false;
        unordered_map<vector<uint64_t>, int, VecHash> seen;
        vector<SubGroup> subs;
        vector<vector<int>> rep_gens;
        vector<int> reps;

        auto register_class = [&](const vector<uint64_t>& bits, const vector<int>& gens, bool cyc) -> bool {
            auto it = seen.find(bits);
            if (it != seen.end()) return false;
            if ((int)subs.size() >= max_subs) { truncated = true; return false; }
            int cid = reps.size();
            int ord = popcount(bits);
            int rep_id = subs.size();
            reps.push_back(rep_id);
            rep_gens.push_back(gens);

            queue<int> q;
            seen[bits] = rep_id;
            subs.push_back({bits, ord, cyc ? 1 : 0, 0, cid});
            q.push(rep_id);
            int orbit_sz = 1;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                auto ub = subs[u].bits;
                for (int gg : gens_G) {
                    auto cb = conjugate(ub, gg);
                    if (seen.find(cb) == seen.end()) {
                        int nid = subs.size();
                        seen[cb] = nid;
                        subs.push_back({cb, ord, cyc ? 1 : 0, 0, cid});
                        q.push(nid);
                        orbit_sz++;
                        if ((int)subs.size() >= max_subs) { truncated = true; break; }
                    }
                }
                if (truncated) break;
            }
            if (orbit_sz == 1 && !truncated) subs[rep_id].is_normal = 1;
            return true;
        };

        // Cyclic subgroups
        for (int g = 0; g < n; ++g) {
            vector<uint64_t> b(words, 0);
            int cur = 0;
            while (!(b[cur >> 6] & (1ULL << (cur & 63)))) {
                b[cur >> 6] |= (1ULL << (cur & 63));
                cur = op(cur, g);
            }
            if (seen.find(b) == seen.end()) {
                register_class(b, {g}, true);
                if (truncated) break;
            }
        }

        vector<int> all_cyc_gens;
        all_cyc_gens.reserve(subs.size());
        for (size_t i = 0; i < subs.size(); ++i) {
            if (subs[i].order <= 1) continue;
            int ord = subs[i].order;
            for (int w = 0; w < words; ++w) {
                uint64_t m = subs[i].bits[w];
                bool found = false;
                while (m) {
                    int bit = __builtin_ctzll(m);
                    int x = (w << 6) | bit;
                    if (x != 0) {
                        int cur = x, cnt = 1;
                        while (cur != 0) { cur = op(cur, x); cnt++; }
                        if (cnt == ord) {
                            all_cyc_gens.push_back(x);
                            found = true;
                            break;
                        }
                    }
                    m &= m - 1;
                }
                if (found) break;
            }
        }

        for (size_t r = 0; r < reps.size(); ++r) {
            if (truncated) break;
            int id = reps[r];
            if (subs[id].order == n) continue;
            auto cur_bits = subs[id].bits;
            auto cur_gens = rep_gens[r];
            for (int g : all_cyc_gens) {
                if (cur_bits[g >> 6] & (1ULL << (g & 63))) continue;
                vector<int> ng = cur_gens;
                ng.push_back(g);
                auto nb = closure(ng);
                if (seen.find(nb) == seen.end()) {
                    register_class(nb, ng, false);
                    if (truncated) break;
                }
            }
        }
        return subs;
    }

    // Ultra-fast Ingleton search with per-G1 prefiltering of G3 and sparse element lists!
    bool search_ingleton(const string& label, int max_subs = 25000) const {
        auto t0 = chrono::steady_clock::now();
        bool truncated = false;
        auto subs = enumerate_subgroups(max_subs, truncated);
        auto t1 = chrono::steady_clock::now();
        double dt_enum = chrono::duration<double>(t1 - t0).count();
        int S = subs.size();
        if (truncated) {
            cout << "[" << label << "] |G|=" << n << " TRUNCATED at " << S << " subs (" << dt_enum << "s) - skipping exhaustive" << endl;
            return false;
        }

        // Precompute non-zero word indices for each subgroup for ultra-fast intersection
        vector<vector<int>> nz_words(S);
        for (int i = 0; i < S; ++i) {
            for (int w = 0; w < words; ++w)
                if (subs[i].bits[w]) nz_words[i].push_back(w);
        }
        auto fast_inter = [&](int a, int b) -> int {
            // iterate over smaller nz_words
            const auto& wa = (nz_words[a].size() <= nz_words[b].size()) ? nz_words[a] : nz_words[b];
            const uint64_t* pa = subs[a].bits.data();
            const uint64_t* pb = subs[b].bits.data();
            int c = 0;
            for (int w : wa) c += __builtin_popcountll(pa[w] & pb[w]);
            return c;
        };
        auto fast_inter3 = [&](int a, int b, int c_id) -> int {
            const auto& wa = nz_words[a]; // typically G1 or small
            const uint64_t* pa = subs[a].bits.data();
            const uint64_t* pb = subs[b].bits.data();
            const uint64_t* pc = subs[c_id].bits.data();
            int cnt = 0;
            for (int w : wa) cnt += __builtin_popcountll(pa[w] & pb[w] & pc[w]);
            return cnt;
        };

        vector<int> class_rep;
        unordered_set<int> seen_c;
        vector<int> cand_g2;
        vector<int> cand_g3;
        for (int i = 0; i < S; ++i) {
            if (subs[i].order > 1 && subs[i].order < n) {
                cand_g3.push_back(i);
                if (!subs[i].is_cyclic && !subs[i].is_normal) {
                    cand_g2.push_back(i);
                    if (seen_c.insert(subs[i].conj_class).second) {
                        class_rep.push_back(i);
                    }
                }
            }
        }

        // Build lookup map for N_G(G1) orbit reduction
        unordered_map<vector<uint64_t>, int, VecHash> sub_id_map;
        sub_id_map.reserve(S * 2);
        for (int i = 0; i < S; ++i) sub_id_map[subs[i].bits] = i;

        long long found = 0;
        double best_ratio = 0.0;
        int b1=-1, b2=-1, b3=-1, b4=-1;

        for (int i1 : class_rep) {
            int o1 = subs[i1].order;

            // Pre-filter cand_g3 for i1!
            vector<pair<int, int>> g3_for_i1; // (i3, o13)
            for (int i3 : cand_g3) {
                int o3 = subs[i3].order;
                int o13 = fast_inter(i1, i3);
                if (o13 > 1 && o13 < o1 && o13 < o3) {
                    g3_for_i1.push_back({i3, o13});
                }
            }
            if (g3_for_i1.size() < 2) continue;

            // Pre-filter cand_g2 for i1: class >= class(i1), 1 < o12 < min(o1, o2)
            vector<pair<int, int>> g2_raw;
            for (int i2 : cand_g2) {
                if (subs[i2].conj_class < subs[i1].conj_class) continue;
                int o2 = subs[i2].order;
                int o12 = fast_inter(i1, i2);
                if (o12 > 1 && o12 < o1 && o12 < o2) {
                    g2_raw.push_back({i2, o12});
                }
            }
            if (g2_raw.empty()) continue;

            // Find elements of N_G(G1) (or just a generating set / sample of N_G(G1), exact if we check elements in G1 + random/all)
            // Actually, even elements of G1 itself normalize G1! Let's use generators of G1 plus any g in G that normalizes G1 if n <= 7000
            vector<int> norm_gens;
            // First get generators of G1
            {
                vector<int> el = {0};
                vector<uint64_t> cov(words, 0); cov[0] = 1;
                for (int w : nz_words[i1]) {
                    uint64_t m = subs[i1].bits[w];
                    while (m) {
                        int x = (w << 6) | __builtin_ctzll(m);
                        if (!(cov[x >> 6] & (1ULL << (x & 63)))) {
                            norm_gens.push_back(x);
                            cov[x >> 6] |= (1ULL << (x & 63));
                            el.push_back(x);
                            for (size_t k = 0; k < el.size(); ++k)
                                for (int g : norm_gens) {
                                    int v = op(el[k], g);
                                    if (!(cov[v >> 6] & (1ULL << (v & 63)))) {
                                        cov[v >> 6] |= (1ULL << (v & 63));
                                        el.push_back(v);
                                    }
                                }
                        }
                        m &= m - 1;
                    }
                }
            }

            // Reduce g2_raw by G1-conjugacy (exact! Since G1 <= N_G(G1)!)
            unordered_set<int> visited_g2;
            visited_g2.reserve(g2_raw.size() * 2);
            vector<pair<int, int>> g2_reps;
            for (auto& p2 : g2_raw) {
                int i2 = p2.first;
                if (visited_g2.count(i2)) continue;
                g2_reps.push_back(p2);
                queue<int> q;
                visited_g2.insert(i2);
                q.push(i2);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    for (int g : norm_gens) {
                        auto cb = conjugate(subs[u].bits, g);
                        int v = sub_id_map[cb];
                        if (visited_g2.insert(v).second) q.push(v);
                    }
                }
            }

            for (auto& p2 : g2_reps) {
                int i2 = p2.first;
                int o12 = p2.second;
                int o2 = subs[i2].order;
                long long g1g2 = (long long)o1 * o2 / o12;

                // Quick upper bound check: max possible s(G3) is min(o13*o23)
                vector<pair<long long, int>> scored;
                long long max_s = 0;
                for (auto& p3 : g3_for_i1) {
                    int i3 = p3.first;
                    int o13 = p3.second;
                    int o3 = subs[i3].order;
                    int o23 = fast_inter(i2, i3);
                    if (o23 <= 1 || o23 == o2 || o23 == o3) continue;
                    int o123 = fast_inter3(i1, i2, i3);
                    long long s = (long long)o13 * o23 / o123;
                    if (s > max_s) max_s = s;
                    scored.push_back({s, i3});
                }
                if (max_s * max_s <= g1g2) continue;

                vector<pair<long long, int>> filt;
                for (auto& p : scored) {
                    if (p.first * max_s > g1g2) filt.push_back(p);
                }
                sort(filt.begin(), filt.end(), [](auto& a, auto& b){ return a.first > b.first; });

                for (size_t a = 0; a < filt.size(); ++a) {
                    long long s3 = filt[a].first;
                    int i3 = filt[a].second;
                    for (size_t b = a + 1; b < filt.size(); ++b) {
                        long long s4 = filt[b].first;
                        if (s3 * s4 <= g1g2) break;
                        int i4 = filt[b].second;
                        int o34 = fast_inter(i3, i4);
                        if (s3 * s4 > g1g2 * o34) {
                            found++;
                            double ratio = (double)(s3 * s4) / (double)(g1g2 * o34);
                            if (ratio > best_ratio) {
                                best_ratio = ratio;
                                b1 = i1; b2 = i2; b3 = i3; b4 = i4;
                            }
                        }
                    }
                }
            }
        }

        auto t2 = chrono::steady_clock::now();
        double dt_search = chrono::duration<double>(t2 - t1).count();
        cout << "[" << label << "] |G|=" << n << (n % 2 == 1 ? " (ODD)" : " (EVEN)")
             << " #subs=" << S << " #ncnn=" << cand_g2.size() << " #cls=" << class_rep.size()
             << " (enum=" << dt_enum << "s, search=" << dt_search << "s) -> ";
        if (found == 0) {
            cout << "OK (0 violations)" << endl;
            return false;
        } else {
            cout << "!!! VIOLATION FOUND !!! count=" << found << " max_ratio=" << best_ratio << endl;
            int o12 = fast_inter(b1, b2);
            int o13 = fast_inter(b1, b3);
            int o14 = fast_inter(b1, b4);
            int o23 = fast_inter(b2, b3);
            int o24 = fast_inter(b2, b4);
            int o34 = fast_inter(b3, b4);
            int o123 = fast_inter3(b1, b2, b3);
            int o124 = fast_inter3(b1, b2, b4);
            cout << "  |G1|=" << subs[b1].order << " |G2|=" << subs[b2].order
                 << " |G3|=" << subs[b3].order << " |G4|=" << subs[b4].order
                 << " |G12|=" << o12 << " |G13|=" << o13 << " |G14|=" << o14
                 << " |G23|=" << o23 << " |G24|=" << o24 << " |G34|=" << o34
                 << " |G123|=" << o123 << " |G124|=" << o124 << endl;
            return true;
        }
    }
};

// --- Group builders ---

Group build_C(int m) {
    Group G; G.n = m;
    G.op_fn = [m](int a, int b) { return (a + b) % m; };
    G.init(); return G;
}

Group build_Cp_rtimes_Cq(int p, int q, int lam) {
    Group G; G.n = p * q;
    vector<int> pows(q, 1);
    for (int i = 1; i < q; ++i) pows[i] = (pows[i-1] * lam) % p;
    G.op_fn = [p, q, pows](int a, int b) {
        int x1 = a / q, t1 = a % q;
        int x2 = b / q, t2 = b % q;
        return ((x1 + pows[t1] * x2) % p) * q + ((t1 + t2) % q);
    };
    G.init(); return G;
}

Group direct_product(const Group& A, const Group& B) {
    Group G; G.n = A.n * B.n;
    int bn = B.n; auto opA = A.op_fn, opB = B.op_fn;
    G.op_fn = [bn, opA, opB](int a, int b) {
        return opA(a / bn, b / bn) * bn + opB(a % bn, b % bn);
    };
    G.init(); return G;
}

Group wreath_Cq(const Group& B, int q) {
    Group G; int bn = B.n, base_n = 1;
    for (int i = 0; i < q; ++i) base_n *= bn;
    G.n = base_n * q;
    auto opB = B.op_fn;
    G.op_fn = [bn, q, opB](int a, int b) {
        int t1 = a % q, u1 = a / q;
        int t2 = b % q, u2 = b / q;
        int v1[8], v2[8], v[8];
        for (int i = 0; i < q; ++i) { v1[i] = u1 % bn; u1 /= bn; }
        for (int i = 0; i < q; ++i) { v2[i] = u2 % bn; u2 /= bn; }
        for (int i = 0; i < q; ++i) v[i] = opB(v1[i], v2[(i + q - t1) % q]);
        int res = 0;
        for (int i = q - 1; i >= 0; --i) res = res * bn + v[i];
        return res * q + ((t1 + t2) % q);
    };
    G.init(); return G;
}

Group build_heis_rtimes_Ck(int p, int lam, int k, int r) {
    Group G; G.n = p * p * p * k;
    vector<int> p1(k, 1), p2(k, 1), p3(k, 1);
    int lr = 1;
    for (int i = 0; i < r; ++i) lr = (lr * lam) % p;
    int lr1 = (lr * lam) % p;
    for (int t = 1; t < k; ++t) {
        p1[t] = (p1[t-1] * lam) % p;
        p2[t] = (p2[t-1] * lr) % p;
        p3[t] = (p3[t-1] * lr1) % p;
    }
    G.op_fn = [p, k, p1, p2, p3](int a, int b) {
        int t1 = a % k; a /= k; int z1 = a % p; a /= p; int y1 = a % p; int x1 = a / p;
        int t2 = b % k; b /= k; int z2 = b % p; b /= p; int y2 = b % p; int x2 = b / p;
        int ax2 = (p1[t1] * x2) % p;
        int ay2 = (p2[t1] * y2) % p;
        int az2 = (p3[t1] * z2) % p;
        int x = (x1 + ax2) % p;
        int y = (y1 + ay2) % p;
        int z = (z1 + az2 + x1 * ay2) % p;
        int t = (t1 + t2) % k;
        return (((x * p + y) * p + z) * k + t);
    };
    G.init(); return G;
}

Group build_SL3_odd_borel(int p, int lam, int k) {
    Group G; G.n = p * p * p * k * k;
    vector<int> pw(k, 1);
    for (int i = 1; i < k; ++i) pw[i] = (pw[i-1] * lam) % p;
    G.op_fn = [p, k, pw](int u, int v) {
        int b1 = u % k; u /= k; int a1 = u % k; u /= k;
        int z1 = u % p; u /= p; int y1 = u % p; int x1 = u / p;
        int b2 = v % k; v /= k; int a2 = v % k; v /= k;
        int z2 = v % p; v /= p; int y2 = v % p; int x2 = v / p;
        int c1 = (2 * k - a1 - b1) % k;
        int c2 = (2 * k - a2 - b2) % k;
        int A1 = pw[a1], B1 = pw[b1], B2 = pw[b2], C2 = pw[c2];
        int a = (a1 + a2) % k, b = (b1 + b2) % k;
        int x = (A1 * x2 + x1 * B2) % p;
        int y = (B1 * y2 + y1 * C2) % p;
        int z = (A1 * z2 + x1 * y2 + z1 * C2) % p;
        return ((((x * p + y) * p + z) * k + a) * k + b);
    };
    G.init(); return G;
}

Group build_AGL2_odd_borel(int p, int lam, int k) {
    Group G; G.n = p * p * p * k * k;
    vector<int> pw(k, 1);
    for (int i = 1; i < k; ++i) pw[i] = (pw[i-1] * lam) % p;
    G.op_fn = [p, k, pw](int e1, int e2) {
        int b1 = e1 % k; e1 /= k; int a1 = e1 % k; e1 /= k;
        int u1 = e1 % p; e1 /= p; int y1 = e1 % p; int x1 = e1 / p;
        int b2 = e2 % k; e2 /= k; int a2 = e2 % k; e2 /= k;
        int u2 = e2 % p; e2 /= p; int y2 = e2 % p; int x2 = e2 / p;
        int A1 = pw[a1], B1 = pw[b1], B2 = pw[b2];
        int x = (x1 + A1 * x2 + u1 * y2) % p;
        int y = (y1 + B1 * y2) % p;
        int u = (A1 * u2 + u1 * B2) % p;
        int a = (a1 + a2) % k, b = (b1 + b2) % k;
        return ((((x * p + y) * p + u) * k + a) * k + b);
    };
    G.init(); return G;
}

// Maximal class p-group of order p^n via F_p[t]/(t^{n-1}) \rtimes C_p? Wait:
// Let's build U_4(3) (order 729, class 3) and a maximal-class 3-group of order 3^6=729, 3^7=2187:
// Wait: A = Z/3^{k} x Z/3^{k}... simpler: semidirect product of Z/p^a x Z/p^b by an automorphism of order p!
// Specifically, in Z_3[w] (3-adic Eisenstein integers, w = primitive cube root of unity, pi = w - 1, pi^2 = -3w):
// Let M_m = Z_3[w] / (pi^m), which has order 3^m! Multiplication by w = 1 + pi is an automorphism of order 3!
// Then M_m \rtimes C_3 has order 3^{m+1} and MAXIMAL CLASS m!!
// Check: M_m as abelian group: for m = 2r, M_m = Z/3^r x Z/3^r with basis (1, pi), w*(1) = 1 + pi, w*(pi) = pi + pi^2 = pi - 3*(1+pi)??
// Exact formula: w^2 + w + 1 = 0!
// Represent Z[w] = Z + Z*w with w^2 = -1 - w.
// Ideal (pi^m) where pi = w - 1:
// Note pi^2 = w^2 - 2w + 1 = -3w, so (pi^{2r}) = (3^r)!!
// So M_{2r} = (Z/3^r) + (Z/3^r)*w, order 3^{2r}!
// Multiplication by w: w*(a + b*w) = a*w + b*(-1 - w) = (-b) + (a - b)*w mod 3^r!
// Check: w^3 = 1! And (w-1)^k = pi^k != 0 for k < 2r, so M_{2r} \rtimes C_3 has order 3^{2r+1} and MAXIMAL CLASS 2r!!
// For r = 3: order 3^7 = 2187, MAXIMAL CLASS 6 (>= 3, well past Paajanen's barrier!!)!
// For r = 2: order 3^5 = 243, MAXIMAL CLASS 4!
Group build_maxclass_3group(int r) {
    int mod = 1;
    for (int i = 0; i < r; ++i) mod *= 3;
    Group G;
    G.n = mod * mod * 3;
    G.op_fn = [mod](int u, int v) {
        int t1 = u % 3; u /= 3; int b1 = u % mod; int a1 = u / mod;
        int t2 = v % 3; v /= 3; int b2 = v % mod; int a2 = v / mod;
        // Apply w^{t1} to (a2, b2):
        // w*(a, b) = (-b, a - b)
        // w^2*(a, b) = (b - a, -a)
        int na2 = a2, nb2 = b2;
        if (t1 == 1) { na2 = (mod - b2) % mod; nb2 = (a2 - b2 + mod) % mod; }
        else if (t1 == 2) { na2 = (b2 - a2 + mod) % mod; nb2 = (mod - a2) % mod; }
        int a = (a1 + na2) % mod;
        int b = (b1 + nb2) % mod;
        int t = (t1 + t2) % 3;
        return ((a * mod + b) * 3 + t);
    };
    G.init(); return G;
}

// Maximal class 5-group of order 5^5 = 3125 (class 4) and 5^6?
// Using Z[zeta_5]/(pi^4) = (Z/5)^4 \rtimes C_5, order 5^5 = 3125 (class 4);
// Using Z[zeta_5]/(pi^5): wait, pi^4 = unit * 5, so Z[zeta_5]/(5) = (Z/5)^4 \rtimes C_5 has order 5^5 = 3125, class 4.
// For class 5 (hitting Paajanen's barrier for p=5!): Z[zeta_5]/(pi^5) has order 5^5, so M_5 \rtimes C_5 has order 5^6 = 15625, class 5!
// Even simpler: C_5 \wr C_5 has order 5^6 = 15625 and class 5!
// And U_4(3): 4x4 upper unitriangular matrices over F_3, order 3^6 = 729, class 3!
Group build_U4(int p) {
    Group G;
    G.n = p*p*p*p*p*p;
    G.op_fn = [p](int u, int v) {
        // 6 entries: a01, a02, a03, a12, a13, a23
        int a[6], b[6];
        for (int i = 5; i >= 0; --i) { a[i] = u % p; u /= p; b[i] = v % p; v /= p; }
        // c01 = a01 + b01
        // c02 = a02 + b02 + a01*b12
        // c03 = a03 + b03 + a01*b13 + a02*b23
        // c12 = a12 + b12
        // c13 = a13 + b13 + a12*b23
        // c23 = a23 + b23
        int c[6];
        c[0] = (a[0] + b[0]) % p;
        c[1] = (a[1] + b[1] + a[0]*b[3]) % p;
        c[2] = (a[2] + b[2] + a[0]*b[4] + a[1]*b[5]) % p;
        c[3] = (a[3] + b[3]) % p;
        c[4] = (a[4] + b[4] + a[3]*b[5]) % p;
        c[5] = (a[5] + b[5]) % p;
        int res = 0;
        for (int i = 0; i < 6; ++i) res = res * p + c[i];
        return res;
    };
    G.init(); return G;
}

// F_5^3 \rtimes (C_31 \rtimes C_3) of order 125 * 93 = 11625? Let's test F_5^3 \rtimes C_31 (order 3875) and with C_3 (11625)
Group build_F125_rtimes(bool include_galois) {
    // F_125 = F_5[t]/(t^3 + 3t + 2) -> check irreducibility mod 5:
    // t=0:2, t=1:1, t=2:8+6+2=1, t=3:27+9+2=3, t=4:64+12+2=3. IRREDUCIBLE!
    // t^3 = 2t + 3 mod 5
    auto mul = [](int a, int b) {
        int av[3] = {a%5, (a/5)%5, a/25};
        int bv[3] = {b%5, (b/5)%5, b/25};
        int c[5] = {0,0,0,0,0};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                c[i+j] = (c[i+j] + av[i]*bv[j]) % 5;
        c[1] = (c[1] + 2*c[3]) % 5; c[0] = (c[0] + 3*c[3]) % 5;
        c[2] = (c[2] + 2*c[4]) % 5; c[1] = (c[1] + 3*c[4]) % 5;
        return c[0] + 5*c[1] + 25*c[2];
    };
    auto add = [](int a, int b) {
        return ((a%5 + b%5)%5) + 5*(((a/5)%5 + (b/5)%5)%5) + 25*((a/25 + b/25)%5);
    };
    int gen31 = 1;
    for (int x = 2; x < 125; ++x) {
        int cur = x, ord = 1;
        while (cur != 1) { cur = mul(cur, x); ord++; }
        if (ord == 31) { gen31 = x; break; }
    }
    vector<int> p31(31, 1);
    for (int i = 1; i < 31; ++i) p31[i] = mul(p31[i-1], gen31);
    vector<int> frob(125);
    for (int x = 0; x < 125; ++x) {
        int x2 = mul(x, x);
        frob[x] = mul(mul(x2, x2), x);
    }
    int q = include_galois ? 3 : 1;
    Group G; G.n = 125 * 31 * q;
    G.op_fn = [mul, add, p31, frob, q](int u, int v) {
        int f1 = u % q; u /= q; int k1 = u % 31; int x1 = u / 31;
        int f2 = v % q; v /= q; int k2 = v % 31; int x2 = v / 31;
        int fx2 = x2;
        for (int i = 0; i < f1; ++i) fx2 = frob[fx2];
        int x = add(x1, mul(p31[k1], fx2));
        int mult = (f1 == 0 ? 1 : (f1 == 1 ? 5 : 25));
        int k = (k1 + mult * k2) % 31;
        int f = (f1 + f2) % q;
        return ((x * 31 + k) * q + f);
    };
    G.init(); return G;
}

// F_7^3 \rtimes (C_19 \rtimes C_3) (order 343 * 57 = 19551) or F_7^3 \rtimes C_19 (order 6517)
Group build_F343_rtimes_C19(bool include_galois) {
    // F_343 = F_7[t]/(t^3 - 2): check cubes mod 7: 0,1,1,6,1,6,6 -> 2 is non-cube! Irreducible!
    // t^3 = 2
    auto mul = [](int a, int b) {
        int av[3] = {a%7, (a/7)%7, a/49};
        int bv[3] = {b%7, (b/7)%7, b/49};
        int c[5] = {0,0,0,0,0};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                c[i+j] = (c[i+j] + av[i]*bv[j]) % 7;
        c[0] = (c[0] + 2*c[3]) % 7;
        c[1] = (c[1] + 2*c[4]) % 7;
        return c[0] + 7*c[1] + 49*c[2];
    };
    auto add = [](int a, int b) {
        return ((a%7 + b%7)%7) + 7*(((a/7)%7 + (b/7)%7)%7) + 49*((a/49 + b/49)%7);
    };
    int gen19 = 1;
    for (int x = 2; x < 343; ++x) {
        int cur = x, ord = 1;
        while (cur != 1) { cur = mul(cur, x); ord++; }
        if (ord == 19) { gen19 = x; break; }
    }
    vector<int> p19(19, 1);
    for (int i = 1; i < 19; ++i) p19[i] = mul(p19[i-1], gen19);
    vector<int> frob(343);
    for (int x = 0; x < 343; ++x) {
        int x2 = mul(x, x), x4 = mul(x2, x2);
        frob[x] = mul(mul(x4, x2), x);
    }
    int q = include_galois ? 3 : 1;
    Group G; G.n = 343 * 19 * q;
    G.op_fn = [mul, add, p19, frob, q](int u, int v) {
        int f1 = u % q; u /= q; int k1 = u % 19; int x1 = u / 19;
        int f2 = v % q; v /= q; int k2 = v % 19; int x2 = v / 19;
        int fx2 = x2;
        for (int i = 0; i < f1; ++i) fx2 = frob[fx2];
        int x = add(x1, mul(p19[k1], fx2));
        int mult = (f1 == 0 ? 1 : (f1 == 1 ? 7 : 11)); // 7^2 = 49 = 11 mod 19
        int k = (k1 + mult * k2) % 19;
        int f = (f1 + f2) % q;
        return ((x * 19 + k) * q + f);
    };
    G.init(); return G;
}

int main() {
    auto test = [](const string& name, const Group& G, int max_subs = 25000) {
        if (!G.verify_sample(2000)) {
            cerr << "AXIOM CHECK FAILED FOR " << name << endl;
            return;
        }
        G.search_ingleton(name, max_subs);
    };

    // Direct products of odd Frobenius groups > 2000
    auto F55 = build_Cp_rtimes_Cq(11, 5, 3);
    test("(C11 rtimes C5)^2 (3025)", direct_product(F55, F55));

    auto F57 = build_Cp_rtimes_Cq(19, 3, 7);
    test("(C19 rtimes C3)^2 (3249)", direct_product(F57, F57));

    auto F39 = build_Cp_rtimes_Cq(13, 3, 3);
    test("(C13 rtimes C3)^2 (1521)", direct_product(F39, F39));

    // Heisenberg rtimes odd C_k (> 2000)
    test("13^{1+2}_+ rtimes C3 (r=1) (6591)", build_heis_rtimes_Ck(13, 3, 3, 1));
    test("13^{1+2}_+ rtimes C3 (r=2) (6591)", build_heis_rtimes_Ck(13, 3, 3, 2));
    test("11^{1+2}_+ rtimes C5 (r=1) (6655)", build_heis_rtimes_Ck(11, 3, 5, 1));
    test("11^{1+2}_+ rtimes C5 (r=2) (6655)", build_heis_rtimes_Ck(11, 3, 5, 2));
    test("11^{1+2}_+ rtimes C5 (r=3) (6655)", build_heis_rtimes_Ck(11, 3, 5, 3));

    // Odd Borel subgroups > 2000
    test("SL(3,7) odd Borel (3087)", build_SL3_odd_borel(7, 2, 3));
    test("AGL(2,7) odd Borel (3087)", build_AGL2_odd_borel(7, 2, 3));

    // Maximal-class 3-groups (class 4, class 6!) and U4(3)
    test("MaxClass 3-group order 3^5=243 (class 4)", build_maxclass_3group(2));
    test("MaxClass 3-group order 3^7=2187 (class 6)", build_maxclass_3group(3));
    test("U4(3) order 3^6=729 (class 3)", build_U4(3));

    // Wreath products > 2000
    test("C11 wr C3 (3993)", wreath_Cq(build_C(11), 3));
    test("C9 wr C3 (2187)", wreath_Cq(build_C(9), 3));

    // Affine semilinear odd groups > 2000
    test("F125 rtimes C31 (3875)", build_F125_rtimes(false));
    test("F125 rtimes (C31 rtimes C3) (11625)", build_F125_rtimes(true));
    test("F343 rtimes C19 (6517)", build_F343_rtimes_C19(false));

    return 0;
}
