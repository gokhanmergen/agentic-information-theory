// 128-bit-mask port (n<=10) of n56/build_hybrid.cpp, 2026-12-08.
// Hybrid per-T edge-capped S_n-symmetrized Shannon LP builder for (n, k, d = n-1).
// Usage: ./build_hybrid <n> <k> <E1> <E2> <E3> <E4> <E5> <out_prefix> [max_u_plus_E=99]
// For any closed set X with T active targets (1 <= T <= 5) and E non-forced edges,
// X is included iff T <= 5 and E <= E_cap[T] and (u + E <= max_u_plus_E).
// (T = 0 is always included.)
// Every inequality generated is 100% valid for the FULL (n, k, n-1) system!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include <array>
#include <utility>


using u32 = uint32_t;
using u64 = uint64_t;
using M = unsigned __int128;
static inline int pc128(M x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
static inline int ctz128(M x){u64 lo=(u64)x; return lo? __builtin_ctzll(lo) : 64+__builtin_ctzll((u64)(x>>64));}
struct H128{size_t operator()(M x) const {u64 a=(u64)x,b=(u64)(x>>64); return std::hash<u64>()(a ^ (b*0x9e3779b97f4a7c15ULL));}};


// Edges from selected storage nodes are forced by closure. Canonicalize the
// remaining directed graph with storage membership as part of the vertex color.
inline M canonical_repair_mask(
    M mask, int n, const int (&edge_idx)[10][10], const M (&out_mask)[10]) {
    std::array<int, 10> in_degree{}, out_degree{};
    std::array<std::pair<int, int>, 90> edges{};
    int num_edges = 0;
    int num_nodes = 0;
    for (int source = 0; source < n; ++source) {
        if ((mask >> source) & 1) {
            ++num_nodes;
            continue;
        }
        for (int target = 0; target < n; ++target) {
            if (source != target && ((mask >> edge_idx[source][target]) & 1)) {
                edges[num_edges++] = {source, target};
                ++out_degree[source];
                ++in_degree[target];
            }
        }
    }

    // Storage nodes come first. Any graph isomorphism preserves membership
    // and both free degrees, so only ties within a color need permutation.
    std::array<std::pair<int, int>, 10> order{};
    for (int node = 0; node < n; ++node) {
        int is_unstored = 1 - ((mask >> node) & 1);
        order[node] = {256 * is_unstored + 16 * out_degree[node] + in_degree[node], node};
    }
    std::sort(order.begin(), order.begin() + n);
    M forced = (((M)1) << num_nodes) - 1;
    for (int node = 0; node < num_nodes; ++node) forced |= out_mask[node];

    std::array<int, 10> labels{};
    M best = ~(M)0;
    auto enumerate = [&](auto& self, int begin) -> void {
        if (begin == n) {
            M candidate = forced;
            for (int i = 0; i < num_edges; ++i) {
                const auto [source, target] = edges[i];
                candidate |= ((M)1) << edge_idx[labels[source]][labels[target]];
            }
            best = std::min(best, candidate);
            return;
        }
        int end = begin + 1;
        while (end < n && order[end].first == order[begin].first) ++end;
        do {
            for (int i = begin; i < end; ++i) labels[order[i].second] = i;
            self(self, end);
            // The ordering of isolated vertices cannot affect the edge mask.
        } while (order[begin].first % 256 != 0 &&
                 std::next_permutation(order.begin() + begin, order.begin() + end));
    };
    enumerate(enumerate, 0);
    return best;
}




struct HybridSystem {
    int n, k, nvars, max_u_plus_E;
    int E_cap[8];
    int T_max;
    M full_mask, node_bits;
    int edge_idx[10][10];
    M out_mask[10], in_mask[10];

    std::vector<std::vector<int>> sub_perms[8];
    std::vector<std::vector<int>> node_to_std_perm;

    std::vector<M> orbits;
    std::unordered_map<M, int, H128> orbit_id;
    std::unordered_map<M, int, H128> canon_cache;

    HybridSystem(int n_, int k_, const int ec[6], int mupe)
        : n(n_), k(k_), nvars(n_ * n_), max_u_plus_E(mupe) {
        T_max = 0;
        for (int t = 0; t < 8; ++t) E_cap[t] = -1;
        E_cap[0] = 0;
        for (int t = 1; t <= 5; ++t) {
            E_cap[t] = ec[t];
            if (ec[t] >= t) T_max = t;
        }
        full_mask = (((M)1) << nvars) - 1;
        node_bits = (((M)1) << n) - 1;
        for (int i = 0; i < 10; ++i) {
            out_mask[i] = in_mask[i] = 0;
            for (int j = 0; j < 10; ++j) edge_idx[i][j] = -1;
        }
        int idx = n;
        for (int j = 0; j < n; ++j) {
            for (int i = 0; i < n; ++i) {
                if (i != j) {
                    edge_idx[j][i] = idx;
                    out_mask[j] |= (((M)1) << idx);
                    in_mask[i] |= (((M)1) << idx);
                    idx++;
                }
            }
        }
        if (n < 8) for (int u = 0; u < k; ++u) {
            std::vector<int> pU(u), pR(n - u);
            std::iota(pU.begin(), pU.end(), 0);
            do {
                std::iota(pR.begin(), pR.end(), u);
                do {
                    std::vector<int> p(n);
                    for (int i = 0; i < u; ++i) p[i] = pU[i];
                    for (int i = 0; i < n - u; ++i) p[u + i] = pR[i];
                    std::vector<int> vm(nvars);
                    for (int i = 0; i < n; ++i) vm[i] = p[i];
                    for (int j = 0; j < n; ++j)
                        for (int i = 0; i < n; ++i)
                            if (i != j) vm[edge_idx[j][i]] = edge_idx[p[j]][p[i]];
                    sub_perms[u].push_back(std::move(vm));
                } while (std::next_permutation(pR.begin(), pR.end()));
            } while (std::next_permutation(pU.begin(), pU.end()));
        }
        node_to_std_perm.resize(1 << n);
        if (n < 8) for (int nm = 0; nm < (1 << n); ++nm) {
            int u = __builtin_popcount(nm);
            if (u < k) {
                std::vector<int> p(n);
                int idx_in = 0, idx_out = u;
                for (int i = 0; i < n; ++i) {
                    if ((nm >> i) & 1) p[i] = idx_in++;
                    else p[i] = idx_out++;
                }
                std::vector<int> vm(nvars);
                for (int i = 0; i < n; ++i) vm[i] = p[i];
                for (int j = 0; j < n; ++j)
                    for (int i = 0; i < n; ++i)
                        if (i != j) vm[edge_idx[j][i]] = edge_idx[p[j]][p[i]];
                node_to_std_perm[nm] = std::move(vm);
            }
        }
    }

    inline M close(M mask) const {
        while (true) {
            M prev = mask;
            for (int j = 0; j < n; ++j)
                if ((mask >> j) & 1) mask |= out_mask[j];
            for (int i = 0; i < n; ++i)
                if (!((mask >> i) & 1) && (mask & in_mask[i]) == in_mask[i])
                    mask |= (((M)1) << i);
            if (pc128(mask & node_bits) >= k) return full_mask;
            if (mask == prev) return mask;
        }
    }

    inline M apply_perm(M mask, const std::vector<int>& vm) const {
        M out = 0;
        while (mask) {
            int b = ctz128(mask);
            out |= (((M)1) << vm[b]);
            mask &= mask - 1;
        }
        return out;
    }

    inline bool in_family(M X) const {
        if (X == full_mask) return true;
        int u = pc128(X & node_bits);
        int t_cnt = 0, e_cnt = 0;
        for (int i = 0; i < n; ++i) {
            bool has = false;
            for (int j = 0; j < n; ++j) {
                if (j == i) continue;
                if (((X >> edge_idx[j][i]) & 1) && !((X >> j) & 1)) {
                    has = true;
                    e_cnt++;
                }
            }
            if (has) t_cnt++;
        }
        if (t_cnt > T_max) return false;
        if (e_cnt > E_cap[t_cnt]) return false;
        if (u + e_cnt > max_u_plus_E) return false;
        return true;
    }

    int get_or_add_orbit(M closed_mask, bool allow_insert) {
        if (closed_mask == full_mask) {
            auto it = orbit_id.find(full_mask);
            if (it != orbit_id.end()) return it->second;
            if (!allow_insert) return -1;
            int oid = (int)orbits.size();
            orbits.push_back(full_mask);
            orbit_id[full_mask] = oid;
            return oid;
        }
        auto it = canon_cache.find(closed_mask);
        if (it != canon_cache.end()) return it->second;
        const int nm = static_cast<int>(closed_mask & node_bits);
        const M std_m = n >= 8 ? canonical_repair_mask(closed_mask, n, edge_idx, out_mask)
                                  : apply_perm(closed_mask, node_to_std_perm[nm]);
        auto it2 = canon_cache.find(std_m);
        if (it2 != canon_cache.end()) {
            canon_cache[closed_mask] = it2->second;
            return it2->second;
        }
        M best = std_m;
        if (n < 8) {
            const int u = __builtin_popcount(nm);
            for (const auto& vm : sub_perms[u]) {
                best = std::min(best, apply_perm(std_m, vm));
            }
        }
        auto it3 = orbit_id.find(best);
        int oid;
        if (it3 != orbit_id.end()) {
            oid = it3->second;
        } else {
            if (!allow_insert) return -1;
            oid = (int)orbits.size();
            orbits.push_back(best);
            orbit_id[best] = oid;
        }
        canon_cache[std_m] = oid;
        canon_cache[closed_mask] = oid;
        return oid;
    }

    void build(const std::string& prefix) {
        auto t0 = std::chrono::steady_clock::now();

        for (int u = 0; u < k; ++u) {
            M base = 0;
            for (int j = 0; j < u; ++j) base |= (((M)1) << j) | out_mask[j];

            std::vector<std::vector<std::pair<int, M>>> choices(n);
            int global_max_e = 0;
            for (int t = 1; t <= T_max; ++t) global_max_e = std::max(global_max_e, E_cap[t]);
            global_max_e = std::min(global_max_e, max_u_plus_E - u);

            for (int i = 0; i < n; ++i) {
                std::vector<int> bits;
                for (int j = u; j < n; ++j)
                    if (j != i) bits.push_back(edge_idx[j][i]);
                int limit = (i < u) ? (1 << bits.size()) : ((1 << bits.size()) - 1);
                for (int sub = 1; sub < limit; ++sub) {
                    int pc = __builtin_popcount(sub);
                    if (pc > global_max_e) continue;
                    M mm = 0;
                    for (size_t b = 0; b < bits.size(); ++b)
                        if ((sub >> b) & 1) mm |= (((M)1) << bits[b]);
                    choices[i].push_back({pc, mm});
                }
            }

            get_or_add_orbit(base, true);
            for (int t_in = 0; t_in <= std::min(u, T_max); ++t_in) {
                for (int t_out = 0; t_out <= std::min(n - u, T_max - t_in); ++t_out) {
                    int total_t = t_in + t_out;
                    if (total_t == 0) continue;
                    int e_lim = std::min(E_cap[total_t], max_u_plus_E - u);
                    if (e_lim < total_t) continue;
                    std::vector<int> targets;
                    for (int i = 0; i < t_in; ++i) targets.push_back(i);
                    for (int i = 0; i < t_out; ++i) targets.push_back(u + i);

                    auto dfs = [&](auto& self, int idx, int rem_e, M cur) -> void {
                        if (idx == total_t) {
                            get_or_add_orbit(cur, true);
                            return;
                        }
                        int rem_t = total_t - idx - 1;
                        int tgt = targets[idx];
                        for (const auto& ch : choices[tgt]) {
                            if (ch.first + rem_t <= rem_e) {
                                self(self, idx + 1, rem_e - ch.first, cur | ch.second);
                            }
                        }
                    };
                    dfs(dfs, 0, e_lim, base);
                }
            }
        }
        int full_oid = get_or_add_orbit(full_mask, true);
        int empty_oid = get_or_add_orbit(0, true);
        int node_oid = get_or_add_orbit(close(((M)1) << 0), true);
        int edge_oid = get_or_add_orbit(close(((M)1) << edge_idx[0][1]), true);

        int n_orbits = (int)orbits.size();
        auto t1 = std::chrono::steady_clock::now();
        std::cout << "(" << n << "," << k << "," << (n - 1) << ") hybrid ["
                  << E_cap[1] << "," << E_cap[2] << "," << E_cap[3] << ","
                  << E_cap[4] << "," << E_cap[5] << " | u+E<=" << max_u_plus_E << "]: "
                  << n_orbits << " orbits in "
                  << std::chrono::duration<double>(t1 - t0).count() << "s\n" << std::flush;

        if (prefix == "COUNT_ONLY") return;

        struct Ineq { int oX, o1, o2, o12; M X; int a, b; };
        struct KeyHash {
            size_t operator()(const std::pair<u64, u64>& p) const {
                return std::hash<u64>()(p.first) ^ (std::hash<u64>()(p.second) * 0x9e3779b97f4a7c15ULL);
            }
        };
        std::unordered_set<std::pair<u64, u64>, KeyHash> ineq_set;
        std::vector<Ineq> ineqs;

        auto find_orbit = [&](M cm) -> int {
            if (cm == full_mask) return full_oid;
            if (!in_family(cm)) return -1;
            return get_or_add_orbit(cm, false);
        };

        for (int oid_X = 0; oid_X < n_orbits; ++oid_X) {
            M X = orbits[oid_X];
            if (X == full_mask) continue;
            std::vector<int> absent, oid_v;
            std::vector<M> cl_v;
            for (int v = 0; v < nvars; ++v) {
                if (!((X >> v) & 1)) {
                    M c = close(X | (((M)1) << v));
                    int oc = find_orbit(c);
                    if (oc >= 0) {
                        absent.push_back(v);
                        cl_v.push_back(c);
                        oid_v.push_back(oc);
                    }
                }
            }
            int m = (int)absent.size();
            for (int idx1 = 0; idx1 < m; ++idx1) {
                M c1 = cl_v[idx1]; int o1 = oid_v[idx1];
                for (int idx2 = idx1 + 1; idx2 < m; ++idx2) {
                    M c2 = cl_v[idx2];
                    if (c1 == c2) continue;
                    int o2 = oid_v[idx2];
                    M c12 = close(c1 | c2);
                    int o12 = find_orbit(c12);
                    if (o12 < 0 || o12 == o1 || o12 == o2) continue;
                    int lo = std::min(o1, o2), hi = std::max(o1, o2);
                    std::pair<u64, u64> key{((u64)oid_X << 32) | (u32)lo, ((u64)hi << 32) | (u32)o12};
                    if (ineq_set.insert(key).second) {
                        ineqs.push_back({oid_X, lo, hi, o12, X, absent[idx1], absent[idx2]});
                    }
                }
            }
        }

        std::unordered_set<u64> mono_set;
        std::vector<std::pair<int, int>> monos;
        for (int oid_X = 0; oid_X < n_orbits; ++oid_X) {
            M X = orbits[oid_X];
            if (X == full_mask) continue;
            for (int v = 0; v < nvars; ++v) {
                if (!((X >> v) & 1)) {
                    M c = close(X | (((M)1) << v));
                    int oc = find_orbit(c);
                    if (oc >= 0 && oc != oid_X) {
                        u64 key = ((u64)oid_X << 32) | (u32)oc;
                        if (mono_set.insert(key).second) monos.push_back({oid_X, oc});
                    }
                }
            }
        }

        auto t2 = std::chrono::steady_clock::now();
        std::cout << "  " << ineqs.size() << " sub + " << monos.size() << " mono in "
                  << std::chrono::duration<double>(t2 - t1).count() << "s\n" << std::flush;

        {
            std::ofstream f(prefix + "_meta.txt");
            f << n << " " << k << " " << orbits.size() << " " << ineqs.size() << " "
              << empty_oid << " " << full_oid << " " << node_oid << " " << edge_oid << " "
              << monos.size() << "\n";
        }
        { std::ofstream f(prefix + "_orbits.bin", std::ios::binary); f.write(reinterpret_cast<const char*>(orbits.data()), orbits.size() * sizeof(M)); }
        {
            std::ofstream f(prefix + "_ineqs.bin", std::ios::binary);
            std::vector<int32_t> buf; buf.reserve(ineqs.size() * 4);
            for (const auto& q : ineqs) { buf.push_back(q.oX); buf.push_back(q.o1); buf.push_back(q.o2); buf.push_back(q.o12); }
            f.write(reinterpret_cast<const char*>(buf.data()), buf.size() * sizeof(int32_t));
        }
        {
            std::ofstream f(prefix + "_monos.bin", std::ios::binary);
            std::vector<int32_t> buf; buf.reserve(monos.size() * 2);
            for (const auto& p : monos) { buf.push_back(p.first); buf.push_back(p.second); }
            f.write(reinterpret_cast<const char*>(buf.data()), buf.size() * sizeof(int32_t));
        }
        {
            std::ofstream f(prefix + "_witness.bin", std::ios::binary);
            for (const auto& q : ineqs) {
                f.write(reinterpret_cast<const char*>(&q.X), sizeof(M));
                int32_t ab[2] = {q.a, q.b};
                f.write(reinterpret_cast<const char*>(ab), 2 * sizeof(int32_t));
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 9) {
        std::cerr << "Usage: " << argv[0] << " <n> <k> <E1> <E2> <E3> <E4> <E5> <prefix> [max_u_plus_E=99]\n";
        return 1;
    }
    int n = std::atoi(argv[1]), k = std::atoi(argv[2]);
    int ec[6] = {0, std::atoi(argv[3]), std::atoi(argv[4]), std::atoi(argv[5]), std::atoi(argv[6]), std::atoi(argv[7])};
    std::string prefix = argv[8];
    int mupe = (argc >= 10) ? std::atoi(argv[9]) : 99;
    if (n < 8 || n > 10 || k < 1 || k >= n) {
        std::cerr << "Expected 8 <= n <= 10 and 1 <= k < n\n";
        return 1;
    }
    HybridSystem sys(n, k, ec, mupe);
    sys.build(prefix);
    return 0;
}
