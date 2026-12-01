#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <unordered_set>
#include <unordered_map>
#include <queue>
#include <numeric>
#include <string>

using namespace std;

// Bitset of dynamic word count
struct SubGroup {
    vector<uint64_t> bits;
    int order;
    int is_cyclic;
    int is_normal;
    int conj_class;
};

struct Group {
    int n;
    int words;
    vector<uint16_t> mul; // mul[a*n + b]
    vector<uint16_t> inv;
    vector<string> names;

    inline uint16_t op(uint16_t a, uint16_t b) const { return mul[a * n + b]; }

    void compute_inv() {
        inv.resize(n);
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b)
                if (op(a, b) == 0) { inv[a] = b; break; }
    }

    bool verify_axioms() const {
        for (int a = 0; a < n; ++a)
            if (op(0, a) != a || op(a, 0) != a) return false;
        // sample or full associativity for small n
        if (n <= 600) {
            for (int a = 0; a < n; ++a)
                for (int b = 0; b < n; ++b) {
                    int ab = op(a, b);
                    for (int c = 0; c < n; ++c)
                        if (op(ab, c) != op(a, op(b, c))) return false;
                }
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
            for (int g : gens) {
                add(op(x, g));
            }
        }
        return bits;
    }

    vector<uint64_t> closure_add(const vector<uint64_t>& base, int new_gen) const {
        vector<uint64_t> bits = base;
        vector<int> elems;
        vector<int> gens;
        for (int w = 0; w < words; ++w) {
            uint64_t m = bits[w];
            while (m) {
                int b = __builtin_ctzll(m);
                elems.push_back((w << 6) | b);
                m &= m - 1;
            }
        }
        // Actually simpler: start BFS from base elems + new_gen, multiply by base + new_gen?
        // Even better: only need generators, or multiply new elements by all existing.
        // Wait: closure of H and g: queue of newly added elements; multiply on left/right by all elements?
        // Simpler: store cyclic subgroups first, or just BFS multiplying elems by (existing generators? no, multiply by elems[j] on right, or keep a small gen list).
        // Let's do standard: maintain queue; actually if we multiply every elem by every elem in base? Too slow if base is large.
        // Better: just find a small generating set of base (at most log2(|base|) elements)!
        vector<uint64_t> sub(words, 0);
        sub[0] |= 1ULL;
        vector<int> sub_elems = {0};
        vector<int> gset;
        for (int x : elems) {
            if (!(sub[x >> 6] & (1ULL << (x & 63)))) {
                gset.push_back(x);
                // expand sub with gset
                sub[x >> 6] |= (1ULL << (x & 63));
                sub_elems.push_back(x);
                for (size_t i = 0; i < sub_elems.size(); ++i) {
                    int u = sub_elems[i];
                    for (int g : gset) {
                        int v = op(u, g);
                        if (!(sub[v >> 6] & (1ULL << (v & 63)))) {
                            sub[v >> 6] |= (1ULL << (v & 63));
                            sub_elems.push_back(v);
                        }
                    }
                }
            }
        }
        gset.push_back(new_gen);
        if (!(sub[new_gen >> 6] & (1ULL << (new_gen & 63)))) {
            sub[new_gen >> 6] |= (1ULL << (new_gen & 63));
            sub_elems.push_back(new_gen);
        }
        for (size_t i = 0; i < sub_elems.size(); ++i) {
            int u = sub_elems[i];
            for (int g : gset) {
                int v = op(u, g);
                if (!(sub[v >> 6] & (1ULL << (v & 63)))) {
                    sub[v >> 6] |= (1ULL << (v & 63));
                    sub_elems.push_back(v);
                }
            }
        }
        return sub;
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

    bool is_subset(const vector<uint64_t>& a, const vector<uint64_t>& b) const {
        for (int i = 0; i < words; ++i)
            if ((a[i] & ~b[i]) != 0) return false;
        return true;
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

    vector<SubGroup> enumerate_subgroups() const {
        struct VecHash {
            size_t operator()(const vector<uint64_t>& v) const {
                size_t h = 1469598103934665603ULL;
                for (uint64_t x : v) {
                    h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                }
                return h;
            }
        };

        unordered_map<vector<uint64_t>, int, VecHash> seen;
        vector<vector<uint64_t>> subs;
        vector<vector<int>> gens_list;
        vector<int> is_cyc;

        auto add_sub = [&](const vector<uint64_t>& bits, const vector<int>& gens, bool cyc) -> int {
            auto it = seen.find(bits);
            if (it != seen.end()) {
                if (cyc) is_cyc[it->second] = 1;
                return -1;
            }
            int id = subs.size();
            seen[bits] = id;
            subs.push_back(bits);
            gens_list.push_back(gens);
            is_cyc.push_back(cyc ? 1 : 0);
            return id;
        };

        // Start with all cyclic subgroups
        vector<vector<uint64_t>> cyclic_bits;
        vector<int> cyclic_gen;
        for (int g = 0; g < n; ++g) {
            vector<uint64_t> b(words, 0);
            int cur = 0;
            while (!(b[cur >> 6] & (1ULL << (cur & 63)))) {
                b[cur >> 6] |= (1ULL << (cur & 63));
                cur = op(cur, g);
            }
            if (add_sub(b, {g}, true) != -1) {
                cyclic_bits.push_back(b);
                cyclic_gen.push_back(g);
            }
        }

        // BFS: add cyclic generators to existing subgroups
        for (size_t idx = 0; idx < subs.size(); ++idx) {
            auto cur_bits = subs[idx];
            auto cur_gens = gens_list[idx];
            int cur_ord = popcount(cur_bits);
            if (cur_ord == n) continue;
            for (size_t c = 0; c < cyclic_gen.size(); ++c) {
                int g = cyclic_gen[c];
                if (cur_bits[g >> 6] & (1ULL << (g & 63))) continue;
                // Generate <cur_gens, g>
                vector<int> ng = cur_gens;
                ng.push_back(g);
                auto nb = closure(ng);
                add_sub(nb, ng, false);
            }
        }

        vector<SubGroup> result(subs.size());
        // Find generators of G for normality check
        vector<int> g_gens;
        {
            vector<uint64_t> sub(words, 0);
            sub[0] = 1ULL;
            vector<int> el = {0};
            for (int x = 1; x < n; ++x) {
                if (!(sub[x >> 6] & (1ULL << (x & 63)))) {
                    g_gens.push_back(x);
                    sub[x >> 6] |= (1ULL << (x & 63));
                    el.push_back(x);
                    for (size_t i = 0; i < el.size(); ++i)
                        for (int gg : g_gens) {
                            int v = op(el[i], gg);
                            if (!(sub[v >> 6] & (1ULL << (v & 63)))) {
                                sub[v >> 6] |= (1ULL << (v & 63));
                                el.push_back(v);
                            }
                        }
                }
            }
        }

        for (size_t i = 0; i < subs.size(); ++i) {
            result[i].bits = subs[i];
            result[i].order = popcount(subs[i]);
            result[i].is_cyclic = is_cyc[i];
            bool norm = true;
            for (int gg : g_gens) {
                if (conjugate(subs[i], gg) != subs[i]) { norm = false; break; }
            }
            result[i].is_normal = norm ? 1 : 0;
            result[i].conj_class = -1;
        }

        // Compute conjugacy classes
        int cid = 0;
        for (size_t i = 0; i < subs.size(); ++i) {
            if (result[i].conj_class != -1) continue;
            queue<int> q;
            result[i].conj_class = cid;
            q.push(i);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                for (int gg : g_gens) {
                    auto cb = conjugate(subs[u], gg);
                    int v = seen[cb];
                    if (result[v].conj_class == -1) {
                        result[v].conj_class = cid;
                        q.push(v);
                    }
                }
            }
            cid++;
        }
        return result;
    }

    void search_ingleton(const string& label, int max_print = 3) const {
        auto subs = enumerate_subgroups();
        int S = subs.size();
        // Collect conjugacy class reps for G1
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
        cout << "=== " << label << " (|G|=" << n << ", #subs=" << S
             << ", #non-cyc-non-norm=" << cand_g2.size()
             << ", #classes=" << class_rep.size() << ") ===" << endl;

        int found = 0;
        double best_ratio = 0.0;
        int b1=-1, b2=-1, b3=-1, b4=-1;

        for (int i1 : class_rep) {
            int o1 = subs[i1].order;
            for (int i2 : cand_g2) {
                if (subs[i2].conj_class < subs[i1].conj_class) continue;
                int o2 = subs[i2].order;
                int o12 = inter_size(subs[i1].bits, subs[i2].bits);
                if (o12 <= 1 || o12 == o1 || o12 == o2) continue;
                long long g1g2 = (long long)o1 * o2 / o12;

                // Score all valid G3
                vector<pair<long long, int>> scored;
                scored.reserve(cand_g3.size());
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

                // Filter and sort descending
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

        if (found == 0) {
            cout << "  NO VIOLATIONS FOUND." << endl;
        } else {
            cout << "  VIOLATION FOUND! count(modulo G1-conj)=" << found
                 << ", max ratio=" << best_ratio << endl;
            auto show = [&](const string& tag, int id) {
                cout << "    " << tag << ": order=" << subs[id].order
                     << " cyclic=" << subs[id].is_cyclic
                     << " normal=" << subs[id].is_normal << " elems={";
                int cnt = 0;
                for (int x = 0; x < n; ++x) {
                    if (subs[id].bits[x >> 6] & (1ULL << (x & 63))) {
                        if (cnt++) cout << ", ";
                        if (cnt <= 16) cout << names[x];
                    }
                }
                if (cnt > 16) cout << ", ... (" << cnt << " total)";
                cout << "}" << endl;
            };
            show("G1", b1);
            show("G2", b2);
            show("G3", b3);
            show("G4", b4);
            int o12 = inter_size(subs[b1].bits, subs[b2].bits);
            int o13 = inter_size(subs[b1].bits, subs[b3].bits);
            int o14 = inter_size(subs[b1].bits, subs[b4].bits);
            int o23 = inter_size(subs[b2].bits, subs[b3].bits);
            int o24 = inter_size(subs[b2].bits, subs[b4].bits);
            int o34 = inter_size(subs[b3].bits, subs[b4].bits);
            int o123 = inter3_size(subs[b1].bits, subs[b2].bits, subs[b3].bits);
            int o124 = inter3_size(subs[b1].bits, subs[b2].bits, subs[b4].bits);
            cout << "    |G1|=" << subs[b1].order << " |G2|=" << subs[b2].order
                 << " |G3|=" << subs[b3].order << " |G4|=" << subs[b4].order << endl;
            cout << "    |G12|=" << o12 << " |G13|=" << o13 << " |G14|=" << o14
                 << " |G23|=" << o23 << " |G24|=" << o24 << " |G34|=" << o34
                 << " |G123|=" << o123 << " |G124|=" << o124 << endl;
            long long lhs = (long long)o12 * o13 * o14 * o23 * o24;
            long long rhs = (long long)subs[b1].order * subs[b2].order * o34 * o123 * o124;
            cout << "    LHS=" << lhs << " > RHS=" << rhs
                 << " (|G1G2|=" << (subs[b1].order * subs[b2].order / o12)
                 << ", |G13G23|=" << (o13 * o23 / o123)
                 << ", |G14G24|=" << (o14 * o24 / o124) << ")" << endl;
        }
    }
};

// Build A4
Group build_A4() {
    // A4 = F4^+ \rtimes C3: elements (v, t) with v in {0,1,2,3} (F4), t in {0,1,2}
    // Multiplication in F4: 0->0, 1->1, 2->w, 3->w+1, w^2 = w+1.
    // Act by w^t: w*1=2, w*2=3, w*3=1.
    int mulw[4] = {0, 2, 3, 1};
    auto act = [&](int t, int v) {
        for (int i = 0; i < t; ++i) v = mulw[v];
        return v;
    };
    Group G;
    G.n = 12;
    G.words = 1;
    G.mul.resize(144);
    G.names.resize(12);
    for (int v = 0; v < 4; ++v)
        for (int t = 0; t < 3; ++t)
            G.names[v * 3 + t] = "(" + to_string(v) + "," + to_string(t) + ")";
    for (int v1 = 0; v1 < 4; ++v1)
      for (int t1 = 0; t1 < 3; ++t1)
        for (int v2 = 0; v2 < 4; ++v2)
          for (int t2 = 0; t2 < 3; ++t2) {
              int v = v1 ^ act(t1, v2);
              int t = (t1 + t2) % 3;
              G.mul[(v1*3+t1)*12 + (v2*3+t2)] = v*3 + t;
          }
    G.compute_inv();
    return G;
}

Group direct_product(const Group& A, const Group& B) {
    Group G;
    G.n = A.n * B.n;
    G.words = (G.n + 63) / 64;
    G.mul.resize(G.n * G.n);
    G.names.resize(G.n);
    for (int a = 0; a < A.n; ++a)
        for (int b = 0; b < B.n; ++b)
            G.names[a * B.n + b] = A.names[a] + "x" + B.names[b];
    for (int a1 = 0; a1 < A.n; ++a1)
      for (int b1 = 0; b1 < B.n; ++b1)
        for (int a2 = 0; a2 < A.n; ++a2)
          for (int b2 = 0; b2 < B.n; ++b2)
              G.mul[(a1*B.n + b1)*G.n + (a2*B.n + b2)] = A.op(a1, a2)*B.n + B.op(b1, b2);
    G.compute_inv();
    return G;
}

// Build p^{1+2}_+ \rtimes C_k where t acts on (x, y, z) by (lam * x, lam^r * y, lam^{r+1} * z)
// Heisenberg product: (x1, y1, z1) * (x2, y2, z2) = (x1+x2, y1+y2, z1+z2 + x1*y2) mod p
Group build_heis_semidirect(int p, int lam, int k, int r) {
    Group G;
    int p3 = p * p * p;
    G.n = p3 * k;
    G.words = (G.n + 63) / 64;
    G.mul.resize(G.n * G.n);
    G.names.resize(G.n);
    auto idx = [&](int x, int y, int z, int t) {
        return (((x * p + y) * p + z) * k + t);
    };
    vector<int> p1(k), p2(k), p3w(k);
    int cur1 = 1, cur2 = 1, cur3 = 1;
    int lam_r = 1;
    for (int i = 0; i < r; ++i) lam_r = (lam_r * lam) % p;
    int lam_r1 = (lam_r * lam) % p;
    for (int t = 0; t < k; ++t) {
        p1[t] = cur1; p2[t] = cur2; p3w[t] = cur3;
        cur1 = (cur1 * lam) % p;
        cur2 = (cur2 * lam_r) % p;
        cur3 = (cur3 * lam_r1) % p;
    }
    for (int x = 0; x < p; ++x)
      for (int y = 0; y < p; ++y)
        for (int z = 0; z < p; ++z)
          for (int t = 0; t < k; ++t)
            G.names[idx(x,y,z,t)] = "(" + to_string(x) + "," + to_string(y) + "," + to_string(z) + ";" + to_string(t) + ")";

    for (int x1 = 0; x1 < p; ++x1)
      for (int y1 = 0; y1 < p; ++y1)
        for (int z1 = 0; z1 < p; ++z1)
          for (int t1 = 0; t1 < k; ++t1) {
            int id1 = idx(x1,y1,z1,t1);
            for (int x2 = 0; x2 < p; ++x2)
              for (int y2 = 0; y2 < p; ++y2)
                for (int z2 = 0; z2 < p; ++z2)
                  for (int t2 = 0; t2 < k; ++t2) {
                    int ax2 = (p1[t1] * x2) % p;
                    int ay2 = (p2[t1] * y2) % p;
                    int az2 = (p3w[t1] * z2) % p;
                    int x = (x1 + ax2) % p;
                    int y = (y1 + ay2) % p;
                    int z = (z1 + az2 + x1 * ay2) % p;
                    int t = (t1 + t2) % k;
                    G.mul[id1 * G.n + idx(x2,y2,z2,t2)] = idx(x,y,z,t);
                  }
          }
    G.compute_inv();
    return G;
}

int main() {
    auto A4 = build_A4();
    auto A4xA4 = direct_product(A4, A4);
    if (!A4xA4.verify_axioms()) { cerr << "A4xA4 axiom fail!" << endl; return 1; }
    A4xA4.search_ingleton("A4 x A4");

    // 5^{1+2}_+ \rtimes C_4, primitive root mod 5 is 2
    for (int r = 0; r < 4; ++r) {
        auto H = build_heis_semidirect(5, 2, 4, r);
        if (!H.verify_axioms()) { cerr << "Heis axiom fail r=" << r << endl; return 1; }
        H.search_ingleton("5^{1+2}_+ rtimes C_4 (r=" + to_string(r) + ")");
    }
    return 0;
}
