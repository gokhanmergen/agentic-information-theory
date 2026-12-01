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
        // Compute inverses using powers (fast: O(n * max_order) or just power cycle)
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
            for (int i = 1; i < m; ++i) {
                inv[cyc[i]] = cyc[m - i];
            }
        }
        // Find small generating set of G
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

    bool verify_sample(int trials = 5000) const {
        for (int a = 0; a < n; ++a) {
            if (op(0, a) != a || op(a, 0) != a) return false;
            if (op(a, inv[a]) != 0 || op(inv[a], a) != 0) return false;
        }
        uint64_t rng = 123456789ULL;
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

    int inter_size(const vector<uint64_t>& a, const vector<uint64_t>& b) const {
        int c = 0;
        for (int i = 0; i < words; ++i) c += __builtin_popcountll(a[i] & b[i]);
        return c;
    }

    int inter3_size(const vector<uint64_t>& a, const vector<uint64_t>& b, const vector<uint64_t>& c) const {
        int cnt = 0;
        for (int i = 0; i < words; ++i) cnt += __builtin_popcountll(a[i] & b[i] & c[i]);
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

    // Fast conjugacy-class BFS subgroup enumeration
    vector<SubGroup> enumerate_subgroups(int max_subs = 100000) const {
        unordered_map<vector<uint64_t>, int, VecHash> seen;
        vector<SubGroup> subs;
        vector<vector<int>> rep_gens;
        vector<int> reps;

        auto register_class = [&](const vector<uint64_t>& bits, const vector<int>& gens, bool cyc) -> bool {
            auto it = seen.find(bits);
            if (it != seen.end()) {
                if (cyc) {
                    int cid = subs[it->second].conj_class;
                    // mark class cyclic if discovered via cyclic
                    subs[it->second].is_cyclic = 1;
                }
                return false;
            }
            if ((int)subs.size() >= max_subs) return false;
            int cid = reps.size();
            int ord = popcount(bits);
            int rep_id = subs.size();
            reps.push_back(rep_id);
            rep_gens.push_back(gens);

            // BFS over conjugacy orbit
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
                    }
                }
            }
            if (orbit_sz == 1) subs[rep_id].is_normal = 1;
            return true;
        };

        // Step 1: all cyclic subgroups
        vector<int> cyc_gens;
        for (int g = 0; g < n; ++g) {
            vector<uint64_t> b(words, 0);
            int cur = 0;
            while (!(b[cur >> 6] & (1ULL << (cur & 63)))) {
                b[cur >> 6] |= (1ULL << (cur & 63));
                cur = op(cur, g);
            }
            auto it = seen.find(b);
            if (it == seen.end()) {
                register_class(b, {g}, true);
            }
        }
        // Collect one generator per cyclic subgroup (all of them)
        // Wait: to find all overgroups of a rep H, we need to try adding ANY cyclic subgroup C of G
        // (not just class reps of C!).
        vector<int> all_cyc_gens;
        all_cyc_gens.reserve(subs.size());
        for (size_t i = 0; i < subs.size(); ++i) {
            if (subs[i].order <= 1) continue;
            // find a generator of cyclic subgroup subs[i]
            int ord = subs[i].order;
            for (int w = 0; w < words; ++w) {
                uint64_t m = subs[i].bits[w];
                bool found = false;
                while (m) {
                    int bit = __builtin_ctzll(m);
                    int x = (w << 6) | bit;
                    if (x != 0) {
                        // check order of x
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

        // Step 2: BFS expanding only conjugacy class representatives!
        for (size_t r = 0; r < reps.size(); ++r) {
            if ((int)subs.size() >= max_subs) break;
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
                    if ((int)subs.size() >= max_subs) break;
                }
            }
        }
        return subs;
    }

    bool search_ingleton(const string& label, int max_subs = 80000) const {
        auto t0 = chrono::steady_clock::now();
        auto subs = enumerate_subgroups(max_subs);
        auto t1 = chrono::steady_clock::now();
        double dt_enum = chrono::duration<double>(t1 - t0).count();
        int S = subs.size();
        bool truncated = (S >= max_subs);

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

        long long found = 0;
        double best_ratio = 0.0;
        int b1=-1, b2=-1, b3=-1, b4=-1;

        // Also compute N_G(G1) orbits on cand_g2? Wait: just do it directly, or skip if small!
        for (int i1 : class_rep) {
            int o1 = subs[i1].order;
            for (int i2 : cand_g2) {
                if (subs[i2].conj_class < subs[i1].conj_class) continue;
                int o2 = subs[i2].order;
                int o12 = inter_size(subs[i1].bits, subs[i2].bits);
                if (o12 <= 1 || o12 == o1 || o12 == o2) continue;
                long long g1g2 = (long long)o1 * o2 / o12;

                vector<pair<long long, int>> scored;
                long long max_s = 0;
                for (int i3 : cand_g3) {
                    int o3 = subs[i3].order;
                    int o13 = inter_size(subs[i1].bits, subs[i3].bits);
                    if (o13 <= 1 || o13 == o1 || o13 == o3) continue;
                    int o23 = inter_size(subs[i2].bits, subs[i3].bits);
                    if (o23 <= 1 || o23 == o2 || o23 == o3) continue;
                    int o123 = inter3_size(subs[i1].bits, subs[i2].bits, subs[i3].bits);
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
                        int o34 = inter_size(subs[i3].bits, subs[i4].bits);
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
             << " #subs=" << S << (truncated ? "+" : "")
             << " #ncnn=" << cand_g2.size() << " #cls=" << class_rep.size()
             << " (enum=" << dt_enum << "s, search=" << dt_search << "s) -> ";
        if (found == 0) {
            cout << "OK (0 violations)" << endl;
            return false;
        } else {
            cout << "!!! VIOLATION FOUND !!! count=" << found << " max_ratio=" << best_ratio << endl;
            int o12 = inter_size(subs[b1].bits, subs[b2].bits);
            int o13 = inter_size(subs[b1].bits, subs[b3].bits);
            int o14 = inter_size(subs[b1].bits, subs[b4].bits);
            int o23 = inter_size(subs[b2].bits, subs[b3].bits);
            int o24 = inter_size(subs[b2].bits, subs[b4].bits);
            int o34 = inter_size(subs[b3].bits, subs[b4].bits);
            int o123 = inter3_size(subs[b1].bits, subs[b2].bits, subs[b3].bits);
            int o124 = inter3_size(subs[b1].bits, subs[b2].bits, subs[b4].bits);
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

// C_p \rtimes C_q with multiplier lam of order q mod p
Group build_Cp_rtimes_Cq(int p, int q, int lam) {
    Group G;
    G.n = p * q;
    vector<int> pows(q, 1);
    for (int i = 1; i < q; ++i) pows[i] = (pows[i-1] * lam) % p;
    G.op_fn = [p, q, pows](int a, int b) {
        int x1 = a / q, t1 = a % q;
        int x2 = b / q, t2 = b % q;
        int x = (x1 + pows[t1] * x2) % p;
        int t = (t1 + t2) % q;
        return x * q + t;
    };
    G.init();
    return G;
}

// F_{p^2}^+ \rtimes C_q where C_q acts via a 2x2 matrix M of order q over F_p
Group build_Fp2_rtimes_Cq(int p, int q, int m00, int m01, int m10, int m11) {
    Group G;
    G.n = p * p * q;
    vector<array<int, 4>> mp(q);
    mp[0] = {1, 0, 0, 1};
    for (int i = 1; i < q; ++i) {
        auto& prev = mp[i-1];
        mp[i] = {
            (prev[0]*m00 + prev[1]*m10) % p,
            (prev[0]*m01 + prev[1]*m11) % p,
            (prev[2]*m00 + prev[3]*m10) % p,
            (prev[2]*m01 + prev[3]*m11) % p
        };
    }
    G.op_fn = [p, q, mp](int a, int b) {
        int t1 = a % q, v1 = a / q, x1 = v1 / p, y1 = v1 % p;
        int t2 = b % q, v2 = b / q, x2 = v2 / p, y2 = v2 % p;
        auto& M = mp[t1];
        int x = (x1 + M[0]*x2 + M[1]*y2) % p;
        int y = (y1 + M[2]*x2 + M[3]*y2) % p;
        int t = (t1 + t2) % q;
        return ((x * p + y) * q + t);
    };
    G.init();
    return G;
}

// Direct product of two groups
Group direct_product(const Group& A, const Group& B) {
    Group G;
    G.n = A.n * B.n;
    int bn = B.n;
    auto opA = A.op_fn;
    auto opB = B.op_fn;
    G.op_fn = [bn, opA, opB](int a, int b) {
        return opA(a / bn, b / bn) * bn + opB(a % bn, b % bn);
    };
    G.init();
    return G;
}

// Wreath product B \wr C_q (base B^q, top C_q shifting cyclically)
Group wreath_Cq(const Group& B, int q) {
    Group G;
    int bn = B.n;
    int base_n = 1;
    for (int i = 0; i < q; ++i) base_n *= bn;
    G.n = base_n * q;
    auto opB = B.op_fn;
    G.op_fn = [bn, q, opB](int a, int b) {
        int t1 = a % q, u1 = a / q;
        int t2 = b % q, u2 = b / q;
        int v1[8], v2[8], v[8];
        for (int i = 0; i < q; ++i) { v1[i] = u1 % bn; u1 /= bn; }
        for (int i = 0; i < q; ++i) { v2[i] = u2 % bn; u2 /= bn; }
        for (int i = 0; i < q; ++i) {
            v[i] = opB(v1[i], v2[(i + q - t1) % q]);
        }
        int res = 0;
        for (int i = q - 1; i >= 0; --i) res = res * bn + v[i];
        return res * q + ((t1 + t2) % q);
    };
    G.init();
    return G;
}

// Cyclic group C_m
Group build_C(int m) {
    Group G;
    G.n = m;
    G.op_fn = [m](int a, int b) { return (a + b) % m; };
    G.init();
    return G;
}

// p^{1+2}_+ \rtimes C_k with (x, y, z) -> (lam*x, lam^r*y, lam^{r+1}*z)
Group build_heis_rtimes_Ck(int p, int lam, int k, int r) {
    Group G;
    G.n = p * p * p * k;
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
    G.init();
    return G;
}

// Upper triangular matrices in SL(3, p) with odd diagonal subgroup of order k^2 (lam of order k)
// Matrices: [lam^a, x, z; 0, lam^b, y; 0, 0, lam^{-a-b}]
Group build_SL3_odd_borel(int p, int lam, int k) {
    Group G;
    G.n = p * p * p * k * k;
    vector<int> pw(k, 1);
    for (int i = 1; i < k; ++i) pw[i] = (pw[i-1] * lam) % p;
    G.op_fn = [p, k, pw](int u, int v) {
        int b1 = u % k; u /= k; int a1 = u % k; u /= k;
        int z1 = u % p; u /= p; int y1 = u % p; int x1 = u / p;
        int b2 = v % k; v /= k; int a2 = v % k; v /= k;
        int z2 = v % p; v /= p; int y2 = v % p; int x2 = v / p;
        int c1 = (2 * k - a1 - b1) % k;
        int c2 = (2 * k - a2 - b2) % k;
        // Matrix product:
        // [A1 x1 z1] [A2 x2 z2] = [A1A2, A1*x2 + x1*B2, A1*z2 + x1*y2 + z1*C2]
        // [0  B1 y1] [0  B2 y2]   [0,    B1B2,          B1*y2 + y1*C2]
        // [0  0  C1] [0  0  C2]   [0,    0,             C1C2]
        int A1 = pw[a1], B1 = pw[b1];
        int B2 = pw[b2], C2 = pw[c2];
        int a = (a1 + a2) % k;
        int b = (b1 + b2) % k;
        int x = (A1 * x2 + x1 * B2) % p;
        int y = (B1 * y2 + y1 * C2) % p;
        int z = (A1 * z2 + x1 * y2 + z1 * C2) % p;
        return ((((x * p + y) * p + z) * k + a) * k + b);
    };
    G.init();
    return G;
}

// Odd-order Borel of AGL(2, p): V = F_p^2, acted on by upper-tri matrices [lam^a, u; 0, lam^b]
Group build_AGL2_odd_borel(int p, int lam, int k) {
    Group G;
    G.n = p * p * p * k * k;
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
        int a = (a1 + a2) % k;
        int b = (b1 + b2) % k;
        return ((((x * p + y) * p + u) * k + a) * k + b);
    };
    G.init();
    return G;
}

// F_3^3 \rtimes (C_13 \rtimes C_3) of order 27 * 39 = 1053 (via F_27: x^3 - x + 1 = 0, w^3 = w - 1)
// Let's also build F_27 \rtimes C_13 (order 351)
Group build_F27_rtimes_C13_C3(bool include_galois) {
    // F_27 = F_3[t]/(t^3 - t + 1). Wait: check if t^3 - t + 1 is irreducible mod 3:
    // t=0: 1, t=1: 1, t=2: 8-2+1=7=1. YES! Irreducible!
    // Check order of t in F_27^* (order 26):
    // t^3 = t + 2. Let's compute powers of t^2 (order 13!).
    auto mul27 = [](int a, int b) {
        int a0 = a % 3, a1 = (a / 3) % 3, a2 = a / 9;
        int b0 = b % 3, b1 = (b / 3) % 3, b2 = b / 9;
        int c[5] = {0, 0, 0, 0, 0};
        int av[3] = {a0, a1, a2}, bv[3] = {b0, b1, b2};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                c[i+j] = (c[i+j] + av[i]*bv[j]) % 3;
        // t^3 = t + 2, t^4 = t^2 + 2t
        c[1] = (c[1] + c[3]) % 3; c[0] = (c[0] + 2*c[3]) % 3;
        c[2] = (c[2] + c[4]) % 3; c[1] = (c[1] + 2*c[4]) % 3;
        return c[0] + 3*c[1] + 9*c[2];
    };
    auto add27 = [](int a, int b) {
        int a0 = a % 3, a1 = (a / 3) % 3, a2 = a / 9;
        int b0 = b % 3, b1 = (b / 3) % 3, b2 = b / 9;
        return ((a0+b0)%3) + 3*((a1+b1)%3) + 9*((a2+b2)%3);
    };
    // Find element of order 13
    int gen13 = 1;
    for (int x = 2; x < 27; ++x) {
        int cur = x, ord = 1;
        while (cur != 1) { cur = mul27(cur, x); ord++; }
        if (ord == 13) { gen13 = x; break; }
    }
    vector<int> p13(13, 1);
    for (int i = 1; i < 13; ++i) p13[i] = mul27(p13[i-1], gen13);
    // Frobenius x -> x^3
    vector<int> frob(27);
    for (int x = 0; x < 27; ++x) frob[x] = mul27(mul27(x, x), x);
    // Find action of frob on gen13: frob(gen13) = gen13^3
    int q = include_galois ? 3 : 1;
    Group G;
    G.n = 27 * 13 * q;
    G.op_fn = [mul27, add27, p13, frob, q](int u, int v) {
        int f1 = u % q; u /= q; int k1 = u % 13; int x1 = u / 13;
        int f2 = v % q; v /= q; int k2 = v % 13; int x2 = v / 13;
        // (x1, k1, f1) * (x2, k2, f2) = (x1 + gen13^{k1} * frob^{f1}(x2), k1 + 3^{f1}*k2 mod 13, f1 + f2 mod q)
        int fx2 = x2;
        for (int i = 0; i < f1; ++i) fx2 = frob[fx2];
        int x = add27(x1, mul27(p13[k1], fx2));
        int mult = (f1 == 0 ? 1 : (f1 == 1 ? 3 : 9));
        int k = (k1 + mult * k2) % 13;
        int f = (f1 + f2) % q;
        return ((x * 13 + k) * q + f);
    };
    G.init();
    return G;
}

int main() {
    auto test = [](const string& name, const Group& G, int max_subs = 60000) {
        if (!G.verify_sample(3000)) {
            cerr << "AXIOM CHECK FAILED FOR " << name << endl;
            return;
        }
        G.search_ingleton(name, max_subs);
    };

    // 1. Direct products of odd-order Frobenius groups (A4 x A4 analogues!)
    {
        // C5^2 \rtimes C3: matrix of order 3 in GL(2, 5): [0, -1; 1, -1] = [0, 4; 1, 4] (char poly x^2 + x + 1, irreducible mod 5!)
        auto F75 = build_Fp2_rtimes_Cq(5, 3, 0, 4, 1, 4);
        test("C5^2 rtimes C3 (75)", F75);
        auto F75_sq = direct_product(F75, F75);
        test("(C5^2 rtimes C3)^2 (5625)", F75_sq);

        auto F21 = build_Cp_rtimes_Cq(7, 3, 2);
        auto F21_sq = direct_product(F21, F21);
        test("(C7 rtimes C3)^2 (441)", F21_sq);
        auto F21_cu = direct_product(F21_sq, F21);
        test("(C7 rtimes C3)^3 (9261)", F21_cu);

        auto F39 = build_Cp_rtimes_Cq(13, 3, 3);
        test("(C13 rtimes C3)^2 (1521)", direct_product(F39, F39));

        auto F55 = build_Cp_rtimes_Cq(11, 5, 3);
        test("(C11 rtimes C5)^2 (3025)", direct_product(F55, F55));

        auto F57 = build_Cp_rtimes_Cq(19, 3, 7);
        test("(C19 rtimes C3)^2 (3249)", direct_product(F57, F57));

        // C7^2 \rtimes C3 with non-scalar action [2, 0; 0, 4] (order 147) and scalar [2, 0; 0, 2]
        auto F147a = build_Fp2_rtimes_Cq(7, 3, 2, 0, 0, 4);
        test("C7^2 rtimes C3 (diag 2,4) (147)", F147a);
        auto F147b = build_Fp2_rtimes_Cq(7, 3, 2, 0, 0, 2);
        test("C7^2 rtimes C3 (scalar 2,2) (147)", F147b);
    }

    // 2. Odd-order supersoluble / Heisenberg / Borel groups > 2000
    {
        for (int r = 0; r < 3; ++r) {
            test("7^{1+2}_+ rtimes C3 (r=" + to_string(r) + ")", build_heis_rtimes_Ck(7, 2, 3, r));
        }
        test("13^{1+2}_+ rtimes C3 (r=1) (6591)", build_heis_rtimes_Ck(13, 3, 3, 1));
        test("11^{1+2}_+ rtimes C5 (r=1) (6655)", build_heis_rtimes_Ck(11, 3, 5, 1));
        test("11^{1+2}_+ rtimes C5 (r=2) (6655)", build_heis_rtimes_Ck(11, 3, 5, 2));

        test("SL(3,7) odd Borel (3087)", build_SL3_odd_borel(7, 2, 3));
        test("AGL(2,7) odd Borel (3087)", build_AGL2_odd_borel(7, 2, 3));

        test("F27 rtimes (C13 rtimes C3) (1053)", build_F27_rtimes_C13_C3(true));
    }

    // 3. Odd-order p-groups of class >= p (Paajanen barrier!) and wreath products
    {
        auto C3 = build_C(3);
        auto C3wrC3 = wreath_Cq(C3, 3);
        test("C3 wr C3 (81)", C3wrC3);
        test("(C3 wr C3)^2 (6561)", direct_product(C3wrC3, C3wrC3), 40000);

        auto C9 = build_C(9);
        test("C9 wr C3 (2187)", wreath_Cq(C9, 3), 40000);

        auto C3xC3 = direct_product(C3, C3);
        test("(C3 x C3) wr C3 (2187)", wreath_Cq(C3xC3, 3), 40000);

        auto C11 = build_C(11);
        test("C11 wr C3 (3993)", wreath_Cq(C11, 3), 40000);
    }

    return 0;
}
