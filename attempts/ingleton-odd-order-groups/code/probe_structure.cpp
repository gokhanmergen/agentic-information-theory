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
#include <iomanip>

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

    bool verify_sample(int trials = 2000) const {
        for (int a = 0; a < n; ++a) {
            if (op(0, a) != a || op(a, 0) != a) return false;
            if (op(a, inv[a]) != 0 || op(inv[a], a) != 0) return false;
        }
        uint64_t rng = 42424242ULL;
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
            if (seen.find(bits) != seen.end()) return false;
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
                        if (cnt == ord) { all_cyc_gens.push_back(x); found = true; break; }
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

    // Check max Ingleton ratio over ALL non-degenerate quadruples where G1*G2 is NOT a subgroup!
    void search_with_max_ratio(const string& label, int max_subs = 20000) const {
        auto t0 = chrono::steady_clock::now();
        bool truncated = false;
        auto subs = enumerate_subgroups(max_subs, truncated);
        auto t1 = chrono::steady_clock::now();
        double dt_enum = chrono::duration<double>(t1 - t0).count();
        int S = subs.size();
        if (truncated) {
            cout << "[" << label << "] |G|=" << n << " TRUNCATED at " << S << " subs (" << dt_enum << "s)" << endl;
            return;
        }

        vector<vector<int>> nz_words(S);
        for (int i = 0; i < S; ++i)
            for (int w = 0; w < words; ++w)
                if (subs[i].bits[w]) nz_words[i].push_back(w);

        auto fast_inter = [&](int a, int b) -> int {
            const auto& wa = (nz_words[a].size() <= nz_words[b].size()) ? nz_words[a] : nz_words[b];
            const uint64_t* pa = subs[a].bits.data();
            const uint64_t* pb = subs[b].bits.data();
            int c = 0;
            for (int w : wa) c += __builtin_popcountll(pa[w] & pb[w]);
            return c;
        };
        auto fast_inter3 = [&](int a, int b, int c_id) -> int {
            const auto& wa = nz_words[a];
            const uint64_t* pa = subs[a].bits.data();
            const uint64_t* pb = subs[b].bits.data();
            const uint64_t* pc = subs[c_id].bits.data();
            int cnt = 0;
            for (int w : wa) cnt += __builtin_popcountll(pa[w] & pb[w] & pc[w]);
            return cnt;
        };

        // Check if G1*G2 is a subgroup: quick check via whether |G1|*|G2|/|G12| divides n and whether G1*G2 = G2*G1 (or check subgroup table!)
        auto is_product_subgroup = [&](int a, int b, int oab) -> bool {
            long long sz = (long long)subs[a].order * subs[b].order / oab;
            if (n % sz != 0) return false;
            // Check if for every x in G1, y in G2, y*x is in G1*G2? Actually just check if <G1, G2> has order sz!
            // Build <G1, G2> quickly: find generators of G1 and G2
            vector<uint64_t> bits = subs[a].bits;
            vector<int> el;
            for (int w : nz_words[a]) {
                uint64_t m = bits[w];
                while (m) { el.push_back((w << 6) | __builtin_ctzll(m)); m &= m - 1; }
            }
            // Add elements of G2 as generators (or just first few)
            vector<int> g2el;
            for (int w : nz_words[b]) {
                uint64_t m = subs[b].bits[w];
                while (m) {
                    int x = (w << 6) | __builtin_ctzll(m);
                    if (!(bits[x >> 6] & (1ULL << (x & 63)))) {
                        g2el.push_back(x);
                        bits[x >> 6] |= (1ULL << (x & 63));
                        el.push_back(x);
                    }
                    m &= m - 1;
                }
            }
            // Check closure under multiplying el by g2el and el_a
            // Even simpler: check if y*x in G1*G2 by forming G1*G2 set directly (size sz) and checking if closed!
            // Actually forming G1*G2 directly takes |G1|*|G2| ops - wait, we only call this on top candidates!
            return false; // we check exact G1G2 subgroupness lazily when ratio >= best_ratio!
        };
        (void)is_product_subgroup;

        auto exact_G1G2_is_sub = [&](int a, int b, int oab) -> bool {
            long long sz = (long long)subs[a].order * subs[b].order / oab;
            if (n % sz != 0) return false;
            vector<int> ea, eb;
            for (int w : nz_words[a]) { uint64_t m = subs[a].bits[w]; while (m) { ea.push_back((w<<6)|__builtin_ctzll(m)); m &= m-1; } }
            for (int w : nz_words[b]) { uint64_t m = subs[b].bits[w]; while (m) { eb.push_back((w<<6)|__builtin_ctzll(m)); m &= m-1; } }
            vector<uint64_t> prod(words, 0);
            for (int x : ea) for (int y : eb) { int z = op(x, y); prod[z >> 6] |= (1ULL << (z & 63)); }
            // G1*G2 is a subgroup iff G2*G1 == G1*G2!
            for (int y : eb) for (int x : ea) {
                int z = op(y, x);
                if (!(prod[z >> 6] & (1ULL << (z & 63)))) return false;
            }
            return true;
        };

        vector<int> class_rep;
        unordered_set<int> seen_c;
        vector<int> cand_g2, cand_g3;
        for (int i = 0; i < S; ++i) {
            if (subs[i].order > 1 && subs[i].order < n) {
                cand_g3.push_back(i);
                if (!subs[i].is_cyclic && !subs[i].is_normal) {
                    cand_g2.push_back(i);
                    if (seen_c.insert(subs[i].conj_class).second) class_rep.push_back(i);
                }
            }
        }

        unordered_map<vector<uint64_t>, int, VecHash> sub_id_map;
        sub_id_map.reserve(S * 2);
        for (int i = 0; i < S; ++i) sub_id_map[subs[i].bits] = i;

        double best_ratio = 0.0;
        long long violations = 0;
        int b1=-1, b2=-1, b3=-1, b4=-1;

        for (int i1 : class_rep) {
            int o1 = subs[i1].order;
            vector<pair<int, int>> g3_for_i1;
            for (int i3 : cand_g3) {
                int o3 = subs[i3].order;
                int o13 = fast_inter(i1, i3);
                if (o13 > 1 && o13 < o1 && o13 < o3) g3_for_i1.push_back({i3, o13});
            }
            if (g3_for_i1.size() < 2) continue;

            vector<pair<int, int>> g2_raw;
            for (int i2 : cand_g2) {
                if (subs[i2].conj_class < subs[i1].conj_class) continue;
                int o2 = subs[i2].order;
                int o12 = fast_inter(i1, i2);
                if (o12 > 1 && o12 < o1 && o12 < o2) g2_raw.push_back({i2, o12});
            }
            if (g2_raw.empty()) continue;

            // G1-orbit reduction on g2
            vector<int> norm_gens;
            {
                vector<int> el = {0}; vector<uint64_t> cov(words, 0); cov[0] = 1;
                for (int w : nz_words[i1]) {
                    uint64_t m = subs[i1].bits[w];
                    while (m) {
                        int x = (w << 6) | __builtin_ctzll(m);
                        if (!(cov[x >> 6] & (1ULL << (x & 63)))) {
                            norm_gens.push_back(x); cov[x >> 6] |= (1ULL << (x & 63)); el.push_back(x);
                            for (size_t k = 0; k < el.size(); ++k)
                                for (int g : norm_gens) {
                                    int v = op(el[k], g);
                                    if (!(cov[v >> 6] & (1ULL << (v & 63)))) {
                                        cov[v >> 6] |= (1ULL << (v & 63)); el.push_back(v);
                                    }
                                }
                        }
                        m &= m - 1;
                    }
                }
            }
            unordered_set<int> visited_g2;
            vector<pair<int, int>> g2_reps;
            for (auto& p2 : g2_raw) {
                int i2 = p2.first;
                if (visited_g2.count(i2)) continue;
                g2_reps.push_back(p2);
                queue<int> q; visited_g2.insert(i2); q.push(i2);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    for (int g : norm_gens) {
                        int v = sub_id_map[conjugate(subs[u].bits, g)];
                        if (visited_g2.insert(v).second) q.push(v);
                    }
                }
            }

            for (auto& p2 : g2_reps) {
                int i2 = p2.first, o12 = p2.second, o2 = subs[i2].order;
                long long g1g2 = (long long)o1 * o2 / o12;
                double thresh = best_ratio; // track max ratio (even <= 1)

                vector<pair<long long, int>> scored;
                long long max_s = 0;
                for (auto& p3 : g3_for_i1) {
                    int i3 = p3.first, o13 = p3.second, o3 = subs[i3].order;
                    int o23 = fast_inter(i2, i3);
                    if (o23 <= 1 || o23 == o2 || o23 == o3) continue;
                    int o123 = fast_inter3(i1, i2, i3);
                    long long s = (long long)o13 * o23 / o123;
                    if (s > max_s) max_s = s;
                    scored.push_back({s, i3});
                }
                if ((double)(max_s * max_s) <= thresh * (double)g1g2 && max_s * max_s <= g1g2) continue;

                // Check if G1G2 is a subgroup only if this pair can beat best_ratio or 1.0
                bool checked_sub = false, is_sub = false;
                sort(scored.begin(), scored.end(), [](auto& a, auto& b){ return a.first > b.first; });
                for (size_t a = 0; a < scored.size(); ++a) {
                    long long s3 = scored[a].first;
                    if ((double)(s3 * max_s) < best_ratio * (double)g1g2 && s3 * max_s <= g1g2) break;
                    int i3 = scored[a].second;
                    for (size_t b = a + 1; b < scored.size(); ++b) {
                        long long s4 = scored[b].first;
                        if ((double)(s3 * s4) < best_ratio * (double)g1g2 && s3 * s4 <= g1g2) break;
                        int i4 = scored[b].second;
                        int o34 = fast_inter(i3, i4);
                        if (o34 == subs[i3].order || o34 == subs[i4].order) continue;
                        double ratio = (double)(s3 * s4) / (double)(g1g2 * o34);
                        if (ratio > 1.0 + 1e-12) {
                            violations++;
                            if (ratio > best_ratio) { best_ratio = ratio; b1=i1; b2=i2; b3=i3; b4=i4; }
                        } else if (ratio > best_ratio) {
                            if (!checked_sub) { is_sub = exact_G1G2_is_sub(i1, i2, o12); checked_sub = true; }
                            if (!is_sub) {
                                best_ratio = ratio; b1=i1; b2=i2; b3=i3; b4=i4;
                            }
                        }
                    }
                }
            }
        }

        auto t2 = chrono::steady_clock::now();
        double dt_search = chrono::duration<double>(t2 - t1).count();
        cout << "[" << label << "] |G|=" << n << " #subs=" << S
             << " (" << fixed << setprecision(2) << dt_enum << "s+" << dt_search << "s)"
             << " violations=" << violations << " max_non_sub_ratio=" << setprecision(5) << best_ratio;
        if (b1 != -1) {
            int o12 = fast_inter(b1, b2), o13 = fast_inter(b1, b3), o14 = fast_inter(b1, b4);
            int o23 = fast_inter(b2, b3), o24 = fast_inter(b2, b4), o34 = fast_inter(b3, b4);
            int o123 = fast_inter3(b1, b2, b3), o124 = fast_inter3(b1, b2, b4);
            cout << " [orders=(" << subs[b1].order << "," << subs[b2].order << "," << subs[b3].order << "," << subs[b4].order
                 << ") ints=(" << o12 << "," << o13 << "," << o14 << "," << o23 << "," << o24 << ";" << o34 << "," << o123 << "," << o124 << ")]";
        }
        cout << endl;
    }

    // Check Boston-Nan (H, phi, K1, K2) ratio for ALL inner automorphisms and any given outer automorphisms!
    // Ratio = (|K1|*|K2|/(|H|*|K1 \cap K2|))^2 * |F| / (|F \cap K1| * |F \cap K2|)
    void scan_boston_nan(const string& label, const vector<pair<string, vector<int>>>& extra_auts = {}) const {
        bool trunc = false;
        auto subs = enumerate_subgroups(15000, trunc);
        if (trunc) { cout << "  [BN " << label << "] truncated" << endl; return; }
        int S = subs.size();

        // Build list of automorphisms: conjugacy class reps of elements of H (inner auts) + extra_auts
        vector<pair<string, vector<int>>> auts = extra_auts;
        // Inner auts: one per conjugacy class of elements of H
        vector<bool> vis(n, false);
        for (int g = 1; g < n; ++g) {
            if (vis[g]) continue;
            // BFS conjugacy class of g
            queue<int> q; vis[g] = true; q.push(g);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int gg : gens_G) {
                    int v = op(op(gg, u), inv[gg]);
                    if (!vis[v]) { vis[v] = true; q.push(v); }
                }
            }
            vector<int> phi(n);
            int gi = inv[g];
            for (int x = 0; x < n; ++x) phi[x] = op(op(g, x), gi);
            auts.push_back({"inner(" + to_string(g) + ")", phi});
        }

        double best_r = 0.0;
        string best_aut;
        int bk1=-1, bk2=-1, bF=0, bFk1=0, bFk2=0, bk12=0;

        for (auto& ap : auts) {
            const auto& phi = ap.second;
            // Compute Fix(phi) bitset
            vector<uint64_t> Fbits(words, 0);
            int Fsz = 0;
            for (int x = 0; x < n; ++x)
                if (phi[x] == x) { Fbits[x >> 6] |= (1ULL << (x & 63)); Fsz++; }
            if (Fsz == n) continue;

            // Find all phi-invariant subgroups K
            vector<pair<int, int>> inv_subs; // (sub_id, |F cap K|)
            for (int i = 0; i < S; ++i) {
                if (subs[i].order <= 1 || subs[i].order == n) continue;
                bool ok = true;
                for (int w = 0; w < words && ok; ++w) {
                    uint64_t m = subs[i].bits[w];
                    while (m) {
                        int x = (w << 6) | __builtin_ctzll(m);
                        int y = phi[x];
                        if (!(subs[i].bits[y >> 6] & (1ULL << (y & 63)))) { ok = false; break; }
                        m &= m - 1;
                    }
                }
                if (ok) {
                    int fk = 0;
                    for (int w = 0; w < words; ++w) fk += __builtin_popcountll(subs[i].bits[w] & Fbits[w]);
                    inv_subs.push_back({i, fk});
                }
            }

            // Check all pairs K1, K2
            for (size_t a = 0; a < inv_subs.size(); ++a) {
                int i1 = inv_subs[a].first, fk1 = inv_subs[a].second;
                long long o1 = subs[i1].order;
                for (size_t b = a + 1; b < inv_subs.size(); ++b) {
                    int i2 = inv_subs[b].first, fk2 = inv_subs[b].second;
                    long long o2 = subs[i2].order;
                    int o12 = 0;
                    for (int w = 0; w < words; ++w) o12 += __builtin_popcountll(subs[i1].bits[w] & subs[i2].bits[w]);
                    if (o12 == o1 || o12 == o2) continue;
                    // Ratio = (o1*o2 / (n * o12))^2 * Fsz / (fk1 * fk2)
                    double k1k2 = (double)o1 * o2 / (double)o12;
                    double r = (k1k2 / (double)n) * (k1k2 / (double)n) * (double)Fsz / (double)(fk1 * fk2);
                    if (r > best_r) {
                        best_r = r; best_aut = ap.first;
                        bk1 = i1; bk2 = i2; bF = Fsz; bFk1 = fk1; bFk2 = fk2; bk12 = o12;
                    }
                }
            }
        }
        cout << "  [BN " << label << " (|H|=" << n << ", |H^2|=" << (long long)n*n
             << ", #auts=" << auts.size() << ")] max_ratio=" << fixed << setprecision(5) << best_r;
        if (bk1 != -1) {
            cout << " aut=" << best_aut << " |K1|=" << subs[bk1].order << " |K2|=" << subs[bk2].order
                 << " |K12|=" << bk12 << " |F|=" << bF << " |FK1|=" << bFk1 << " |FK2|=" << bFk2;
        }
        cout << (best_r > 1.0 + 1e-12 ? " !!! VIOLATOR IN HxH !!!" : "") << endl;
    }
};

// Builders
Group build_C(int m) {
    Group G; G.n = m; G.op_fn = [m](int a, int b) { return (a + b) % m; }; G.init(); return G;
}
Group build_Cp_rtimes_Cq(int p, int q, int lam) {
    Group G; G.n = p * q;
    vector<int> pows(q, 1);
    for (int i = 1; i < q; ++i) pows[i] = (pows[i-1] * lam) % p;
    G.op_fn = [p, q, pows](int a, int b) { return ((a/q + pows[a%q]*(b/q))%p)*q + ((a%q + b%q)%q); };
    G.init(); return G;
}
Group direct_product(const Group& A, const Group& B) {
    Group G; G.n = A.n * B.n; int bn = B.n; auto opA = A.op_fn, opB = B.op_fn;
    G.op_fn = [bn, opA, opB](int a, int b) { return opA(a/bn, b/bn)*bn + opB(a%bn, b%bn); };
    G.init(); return G;
}
Group wreath_Cq(const Group& B, int q) {
    Group G; int bn = B.n, base_n = 1;
    for (int i = 0; i < q; ++i) base_n *= bn;
    G.n = base_n * q; auto opB = B.op_fn;
    G.op_fn = [bn, q, opB](int a, int b) {
        int t1 = a % q, u1 = a / q, t2 = b % q, u2 = b / q;
        int v1[8], v2[8], v[8];
        for (int i = 0; i < q; ++i) { v1[i] = u1 % bn; u1 /= bn; v2[i] = u2 % bn; u2 /= bn; }
        for (int i = 0; i < q; ++i) v[i] = opB(v1[i], v2[(i + q - t1) % q]);
        int res = 0; for (int i = q - 1; i >= 0; --i) res = res * bn + v[i];
        return res * q + ((t1 + t2) % q);
    };
    G.init(); return G;
}
Group build_heis_rtimes_Ck(int p, int lam, int k, int r) {
    Group G; G.n = p*p*p*k;
    vector<int> p1(k, 1), p2(k, 1), p3(k, 1);
    int lr = 1; for (int i = 0; i < r; ++i) lr = (lr * lam) % p;
    int lr1 = (lr * lam) % p;
    for (int t = 1; t < k; ++t) { p1[t] = (p1[t-1]*lam)%p; p2[t] = (p2[t-1]*lr)%p; p3[t] = (p3[t-1]*lr1)%p; }
    G.op_fn = [p, k, p1, p2, p3](int a, int b) {
        int t1 = a%k; a/=k; int z1 = a%p; a/=p; int y1 = a%p; int x1 = a/p;
        int t2 = b%k; b/=k; int z2 = b%p; b/=p; int y2 = b%p; int x2 = b/p;
        int ax2 = (p1[t1]*x2)%p, ay2 = (p2[t1]*y2)%p, az2 = (p3[t1]*z2)%p;
        return ((((x1+ax2)%p)*p + ((y1+ay2)%p))*p + ((z1+az2+x1*ay2)%p))*k + ((t1+t2)%k);
    };
    G.init(); return G;
}
Group build_U4(int p) {
    Group G; G.n = p*p*p*p*p*p;
    G.op_fn = [p](int u, int v) {
        int a[6], b[6], c[6];
        for (int i = 5; i >= 0; --i) { a[i] = u%p; u/=p; b[i] = v%p; v/=p; }
        c[0]=(a[0]+b[0])%p; c[1]=(a[1]+b[1]+a[0]*b[3])%p; c[2]=(a[2]+b[2]+a[0]*b[4]+a[1]*b[5])%p;
        c[3]=(a[3]+b[3])%p; c[4]=(a[4]+b[4]+a[3]*b[5])%p; c[5]=(a[5]+b[5])%p;
        int res = 0; for (int i = 0; i < 6; ++i) res = res*p + c[i]; return res;
    };
    G.init(); return G;
}
Group build_maxclass_3group(int r) {
    int mod = 1; for (int i = 0; i < r; ++i) mod *= 3;
    Group G; G.n = mod*mod*3;
    G.op_fn = [mod](int u, int v) {
        int t1 = u%3; u/=3; int b1 = u%mod; int a1 = u/mod;
        int t2 = v%3; v/=3; int b2 = v%mod; int a2 = v/mod;
        int na2=a2, nb2=b2;
        if (t1==1) { na2=(mod-b2)%mod; nb2=(a2-b2+mod)%mod; }
        else if (t1==2) { na2=(b2-a2+mod)%mod; nb2=(mod-a2)%mod; }
        return (((a1+na2)%mod)*mod + ((b1+nb2)%mod))*3 + ((t1+t2)%3);
    };
    G.init(); return G;
}
// 7^{1+2}_+ \rtimes (C_7 \rtimes C_3) of order 7^4 * 3 = 7203!
// Action of M = [lam^a, u; 0, lam^b] on (x, y, z) in 7^{1+2}_+:
// Take subgroup of GL(2, 7) generated by [1, 1; 0, 1] (order 7) and [2, 0; 0, 1] (order 3, det=2) -> order 21!
// Check M*(x, y) = (2^t * x + u * y, y), det(M) = 2^t, and check Heisenberg automorphism!
// Wait: (x, y, z) -> (x', y', z'): need [M v1, M v2] = det(M) * [v1, v2], with z' = det(M)*z + q(x, y)!
// Specifically, for Heisenberg product (x1,y1,z1)(x2,y2,z2) = (x1+x2, y1+y2, z1+z2 + x1*y2):
// M(x, y) = (A x + u y, B y). Then M(x1,y1)*M(x2,y2) has z-term (A x1 + u y1)*(B y2) = AB x1 y2 + u B y1 y2.
// We need q(x1+x2, y1+y2) - q(x1,y1) - q(x2,y2) = u B y1 y2!
// Since char p = 7 != 2, take q(x, y) = (u * B * inv2) * y^2!!
// Check: q(x1+x2, y1+y2) - q(x1,y1) - q(x2,y2) = u B inv2 * (2 y1 y2) = u B y1 y2! EXACT!
// Check homomorphism M1(M2(x,y,z)) = (M1 M2)(x,y,z):
// Let M1=(A1,u1,B1), M2=(A2,u2,B2), M1*M2 = (A1 A2, A1 u2 + u1 B2, B1 B2).
// z after M2: A2 B2 z + u2 B2 inv2 y^2.
// z after M1(M2): A1 B1 (A2 B2 z + u2 B2 inv2 y^2) + u1 B1 inv2 (B2 y)^2
//   = A1 A2 B1 B2 z + B1 B2 inv2 (A1 u2 + u1 B2) y^2! EXACTLY M1*M2!!
Group build_heis_rtimes_borel21(int p, int lam, int k, int b_exp) {
    // M = [lam^t, u; 0, lam^{b_exp * t}], order p * k!
    int inv2 = (p + 1) / 2;
    vector<int> pA(k, 1), pB(k, 1);
    int lb = 1; for (int i = 0; i < b_exp; ++i) lb = (lb * lam) % p;
    for (int t = 1; t < k; ++t) { pA[t] = (pA[t-1]*lam)%p; pB[t] = (pB[t-1]*lb)%p; }
    Group G; G.n = p*p*p*p*k;
    G.op_fn = [p, k, inv2, pA, pB](int e1, int e2) {
        int t1 = e1%k; e1/=k; int u1 = e1%p; e1/=p; int z1 = e1%p; e1/=p; int y1 = e1%p; int x1 = e1/p;
        int t2 = e2%k; e2/=k; int u2 = e2%p; e2/=p; int z2 = e2%p; e2/=p; int y2 = e2%p; int x2 = e2/p;
        int A1 = pA[t1], B1 = pB[t1], B2 = pB[t2];
        // Apply M1 = (A1, u1, B1) to (x2, y2, z2)
        int mx2 = (A1*x2 + u1*y2) % p;
        int my2 = (B1*y2) % p;
        int mz2 = (A1*B1*z2 + u1*B1*inv2*y2*y2) % p;
        // Heisenberg product
        int x = (x1 + mx2) % p;
        int y = (y1 + my2) % p;
        int z = (z1 + mz2 + x1*my2) % p;
        // Matrix product M1 * M2
        int u = (A1*u2 + u1*B2) % p;
        int t = (t1 + t2) % k;
        return ((((x*p + y)*p + z)*p + u)*k + t);
    };
    G.init(); return G;
}

// 3^{1+4}_+ \rtimes C_5 (order 243 * 5 = 1215):
// Wait: in Sp(4, 3), F_9^* has norm-1? No, F_{81}^* has order 80 = 16*5!
// Let F_81 = F_3[t]/(t^4 + t + 2) (primitive poly mod 3? Let's just use companion matrix of x^4+x^3+x^2+x+1 mod 3!)
// Wait: x^4 + x^3 + x^2 + x + 1 is irreducible mod 3 (roots are 5th roots of unity, order of 3 mod 5 is 4!).
// Does the companion matrix C of x^4+x^3+x^2+x+1 preserve a non-degenerate alternating form J on F_3^4?
// YES! On F_{3^4}, Tr_{81/3}(w * x * y^9) for w with w^9 = -w (i.e. w^{10} = -1? No, w^9 + w = 0 => w^8 = -1, since 16 | 80, exists!)
// Since C acts as multiplication by zeta_5 (which has zeta_5^{10} = 1, so (zeta_5 x)(zeta_5 y)^9 = zeta_5^{10} x y^9 = x y^9), it preserves J!
// Even simpler: find an explicit 4x4 skew-symmetric invertible matrix J mod 3 with C^T J C = J!
Group build_3_14_rtimes_C5() {
    // C = companion matrix of x^4+x^3+x^2+x+1 mod 3:
    // C * e0 = e1, C * e1 = e2, C * e2 = e3, C * e3 = -e0 - e1 - e2 - e3 = 2(e0+e1+e2+e3)
    // Find skew-symmetric J with C^T J C = J:
    // J(e_i, e_j) depends only on i-j mod 5 (using e4 = -(e0+e1+e2+e3)):
    // Let J(e0, e1) = 1, J(e1, e2) = 1, J(e2, e3) = 1, J(e3, e4) = 1, J(e4, e0) = 1;
    // Check J(e0, e2) = a: J(e0, e4) = -1 = -J(e0, e0+e1+e2+e3) = -(1 + a + J(e0,e3)) => J(e0, e3) = -a = 2a!
    // Check C-invariance: J(e0, e2) = J(e1, e3) = J(e2, e4) = -(J(e2,e0)+J(e2,e1)+J(e2,e3)) = -(-a - 1 + 1) = a! YES!
    // Check J(e0, e3) = J(e1, e4) = -(J(e1,e0)+J(e1,e2)+J(e1,e3)) = -(-1 + 1 + a) = -a! YES!
    // Take a = 0! Then J = [0,1,0,0; 2,0,1,0; 0,2,0,1; 0,0,2,0]? Wait: det = 1 != 0!
    // Check C^T J C == J with a=0: J(e3, e4) = J(e3, -(e0+e1+e2+e3)) = -(0 + 0 + 2) = 1! YES!
    // Check bilinear form B(v, w) with B(v,w) - B(w,v) = v^T J w: take B(v, w) = v0*w1 + v1*w2 + v2*w3 (mod 3)!
    // Wait: we need C to preserve B up to a coboundary q(v+w)-q(v)-q(w) = B(Cv, Cw) - B(v, w)!
    // Since char=3 != 2, JUST USE THE SYMMETRIC (1/2 J) FORM: z1 + z2 + 2 * (v1^T J v2) mod 3! (since 2 = -1/2 mod 3, and C preserves J EXACTLY!!)
    // CHECK ASSOCIATIVITY of (v1, z1)*(v2, z2) = (v1+v2, z1+z2 + v1^T J v2):
    // ((v1,z1)(v2,z2))(v3,z3) has z = z1+z2+z3 + v1^T J v2 + (v1+v2)^T J v3 = z1+z2+z3 + v1^T J v2 + v1^T J v3 + v2^T J v3.
    // (v1,z1)((v2,z2)(v3,z3)) has z = z1+z2+z3 + v2^T J v3 + v1^T J (v2+v3). IDENTICAL!!
    // AND C preserves v1^T J v2 EXACTLY!!
    int Cmat[5][4][4];
    int C1[4][4] = {{0,0,0,2},{1,0,0,2},{0,1,0,2},{0,0,1,2}};
    for (int i=0;i<4;++i) for (int j=0;j<4;++j) Cmat[0][i][j] = (i==j);
    for (int t=1;t<5;++t)
        for (int i=0;i<4;++i) for (int j=0;j<4;++j) {
            int s = 0; for (int k=0;k<4;++k) s += Cmat[t-1][i][k]*C1[k][j];
            Cmat[t][i][j] = s % 3;
        }
    Group G; G.n = 243 * 5;
    G.op_fn = [Cmat](int e1, int e2) {
        int t1 = e1%5; e1/=5; int z1 = e1%3; e1/=3;
        int v1[4]; for (int i=3;i>=0;--i) { v1[i]=e1%3; e1/=3; }
        int t2 = e2%5; e2/=5; int z2 = e2%3; e2/=3;
        int v2[4]; for (int i=3;i>=0;--i) { v2[i]=e2%3; e2/=3; }
        int cv2[4];
        for (int i=0;i<4;++i) { int s=0; for (int j=0;j<4;++j) s += Cmat[t1][i][j]*v2[j]; cv2[i]=s%3; }
        // v1^T J cv2 where J = [0,1,0,0; 2,0,1,0; 0,2,0,1; 0,0,2,0]
        int form = (v1[0]*cv2[1] + 2*v1[1]*cv2[0] + v1[1]*cv2[2] + 2*v1[2]*cv2[1] + v1[2]*cv2[3] + 2*v1[3]*cv2[2]) % 3;
        int z = (z1 + z2 + form) % 3;
        int res = 0; for (int i=0;i<4;++i) res = res*3 + ((v1[i]+cv2[i])%3);
        return (res*3 + z)*5 + ((t1+t2)%5);
    };
    G.init(); return G;
}

int main() {
    // 1. Max-ratio probes on prime odd-order groups (and new groups > 2000!)
    cout << "=== PART 1: MAX RATIO & NEW ODD-ORDER GROUPS ===" << endl;
    {
        auto H7203_0 = build_heis_rtimes_borel21(7, 2, 3, 0);
        if (H7203_0.verify_sample()) H7203_0.search_with_max_ratio("7^{1+2}_+ rtimes (C7 rtimes C3) b=0 (7203)");
        auto H7203_1 = build_heis_rtimes_borel21(7, 2, 3, 1);
        if (H7203_1.verify_sample()) H7203_1.search_with_max_ratio("7^{1+2}_+ rtimes (C7 rtimes C3) b=1 (7203)");
        auto H7203_2 = build_heis_rtimes_borel21(7, 2, 3, 2);
        if (H7203_2.verify_sample()) H7203_2.search_with_max_ratio("7^{1+2}_+ rtimes (C7 rtimes C3) b=2 (7203)");

        auto Sp3 = build_3_14_rtimes_C5();
        if (Sp3.verify_sample()) Sp3.search_with_max_ratio("3^{1+4}_+ rtimes C5 (1215)");

        auto C3wrC5 = wreath_Cq(build_C(3), 5);
        if (C3wrC5.verify_sample()) C3wrC5.search_with_max_ratio("C3 wr C5 (1215)");

        auto MC4 = build_maxclass_3group(2);
        MC4.search_with_max_ratio("MaxClass 3^5=243 (class 4)");
        auto MC6 = build_maxclass_3group(3);
        MC6.search_with_max_ratio("MaxClass 3^7=2187 (class 6)");

        auto U4 = build_U4(3);
        U4.search_with_max_ratio("U4(3) (729)");

        auto H1029 = build_heis_rtimes_Ck(7, 2, 3, 1);
        H1029.search_with_max_ratio("7^{1+2}_+ rtimes C3 r=1 (1029)");
    }

    // 2. Boston-Nan H x H scans (testing |G| up to 10^7+ via inner & outer auts of H!)
    cout << "\n=== PART 2: BOSTON-NAN H x H SCANS (ODD |H|) ===" << endl;
    {
        auto C3wrC3 = wreath_Cq(build_C(3), 3);
        // Add an order-2 outer automorphism of C3 wr C3: negate all base coords and invert top C3!
        vector<int> inv_aut(81);
        for (int a = 0; a < 81; ++a) {
            int t = a%3, u = a/3;
            int v0 = u%3, v1 = (u/3)%3, v2 = u/9;
            // swap v1, v2 and negate? Let's check: (v0,v1,v2; t) -> (-v0, -v2, -v1; -t)
            int nv0 = (3-v0)%3, nv1 = (3-v2)%3, nv2 = (3-v1)%3, nt = (3-t)%3;
            inv_aut[a] = ((nv2*3 + nv1)*3 + nv0)*3 + nt;
        }
        // Check if inv_aut is an automorphism
        bool ok_aut = true;
        for (int a = 0; a < 81 && ok_aut; ++a)
            for (int b = 0; b < 81 && ok_aut; ++b)
                if (inv_aut[C3wrC3.op(a, b)] != C3wrC3.op(inv_aut[a], inv_aut[b])) ok_aut = false;
        vector<pair<string, vector<int>>> ea;
        if (ok_aut) ea.push_back({"outer_inv", inv_aut});
        C3wrC3.scan_boston_nan("C3 wr C3", ea);

        auto U4 = build_U4(3);
        // Add outer aut of U4(3): diag(1,-1,1,-1) conjugation AND anti-transpose!
        vector<int> diag_aut(729);
        for (int u = 0; u < 729; ++u) {
            int a[6], t = u;
            for (int i = 5; i >= 0; --i) { a[i] = t%3; t/=3; }
            // signs: a01:-, a02:+, a03:-, a12:-, a13:+, a23:-
            a[0]=(3-a[0])%3; a[2]=(3-a[2])%3; a[3]=(3-a[3])%3; a[5]=(3-a[5])%3;
            int res = 0; for (int i = 0; i < 6; ++i) res = res*3 + a[i];
            diag_aut[u] = res;
        }
        U4.scan_boston_nan("U4(3)", {{"diag_inv", diag_aut}});

        auto H1029 = build_heis_rtimes_Ck(7, 2, 3, 1);
        // Outer aut of 7^{1+2}_+ rtimes C3: (x,y,z;t) -> (y,x,xy-z? no, (x,-y,-z;t) is order 2!)
        vector<int> h_aut2(1029), h_aut6(1029);
        for (int a = 0; a < 1029; ++a) {
            int t=a%3, z=(a/3)%7, y=(a/21)%7, x=a/147;
            // (x, -y, -z; t) -> check: (x1,-y1,-z1)(x2,-y2,-z2) = (x1+x2, -(y1+y2), -(z1+z2+x1*y2))! YES!
            h_aut2[a] = (((x*7 + ((7-y)%7))*7 + ((7-z)%7))*3 + t);
            // (3x, 3y, 9z=2z; t) of order 6!
            h_aut6[a] = ((((3*x)%7)*7 + ((3*y)%7))*7 + ((2*z)%7))*3 + t;
        }
        H1029.scan_boston_nan("7^{1+2}_+ rtimes C3", {{"inv_yz", h_aut2}, {"scale3", h_aut6}});

        auto MC4 = build_maxclass_3group(2);
        MC4.scan_boston_nan("MaxClass 3^5");

        auto Sp3 = build_3_14_rtimes_C5();
        Sp3.scan_boston_nan("3^{1+4}_+ rtimes C5");

        auto C3wrC5 = wreath_Cq(build_C(3), 5);
        C3wrC5.scan_boston_nan("C3 wr C5");
    }

    return 0;
}
