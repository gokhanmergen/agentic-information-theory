// Fast S_n-symmetrized Shannon LP builder restricted to V_m = {W_0..W_{n-1}} U {S_{j->i} : i < m}
// (or optionally all closed sets whose non-forced edges target <= m distinct nodes!).
// Notice: EVERY inequality generated is a genuine elemental submodularity inequality of the
// FULL (n, k, d = n-1) system modulo full S_n symmetry, so EVERY outer bound is 100% valid
// for the full system!
//
// Compile: clang++ -O3 -std=c++17 build_restricted.cpp -o build_restricted
// Usage:   ./build_restricted <n> <k> <m_targets> <out_prefix>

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

using u32 = uint32_t;
using u64 = uint64_t;

struct RestrictedSystem {
    int n, k, m_targets, nvars;
    u64 full_mask;
    u64 node_bits;
    int edge_idx[8][8];
    u64 out_mask[8];
    u64 in_mask[8];

    std::vector<std::vector<int>> sub_perms[8];
    std::vector<std::vector<int>> node_to_std_perm;

    std::vector<u64> orbits;
    std::unordered_map<u64, int> orbit_id;
    std::unordered_map<u64, int> canon_cache;

    RestrictedSystem(int n_, int k_, int m_) : n(n_), k(k_), m_targets(m_), nvars(n_ * n_) {
        full_mask = (1ULL << nvars) - 1ULL;
        node_bits = (1ULL << n) - 1ULL;
        for (int i = 0; i < 8; ++i) {
            out_mask[i] = in_mask[i] = 0;
            for (int j = 0; j < 8; ++j) edge_idx[i][j] = -1;
        }
        int idx = n;
        for (int j = 0; j < n; ++j) {
            for (int i = 0; i < n; ++i) {
                if (i != j) {
                    edge_idx[j][i] = idx;
                    out_mask[j] |= (1ULL << idx);
                    in_mask[i] |= (1ULL << idx);
                    idx++;
                }
            }
        }
        for (int u = 0; u < k; ++u) {
            std::vector<int> pU(u), pR(n - u);
            std::iota(pU.begin(), pU.end(), 0);
            std::iota(pR.begin(), pR.end(), u);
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
        for (int nm = 0; nm < (1 << n); ++nm) {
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

    inline u64 close(u64 mask) const {
        while (true) {
            u64 prev = mask;
            for (int j = 0; j < n; ++j)
                if ((mask >> j) & 1ULL) mask |= out_mask[j];
            for (int i = 0; i < n; ++i)
                if (!((mask >> i) & 1ULL) && (mask & in_mask[i]) == in_mask[i])
                    mask |= (1ULL << i);
            if (__builtin_popcountll(mask & node_bits) >= k) return full_mask;
            if (mask == prev) return mask;
        }
    }

    inline u64 apply_perm(u64 mask, const std::vector<int>& vm) const {
        u64 out = 0;
        while (mask) {
            int b = __builtin_ctzll(mask);
            out |= (1ULL << vm[b]);
            mask &= mask - 1;
        }
        return out;
    }

    int get_or_add_orbit(u64 closed_mask) {
        if (closed_mask == full_mask) {
            auto it = orbit_id.find(full_mask);
            if (it != orbit_id.end()) return it->second;
            int oid = (int)orbits.size();
            orbits.push_back(full_mask);
            orbit_id[full_mask] = oid;
            return oid;
        }
        auto it = canon_cache.find(closed_mask);
        if (it != canon_cache.end()) return it->second;
        int nm = (int)(closed_mask & node_bits);
        u64 std_m = apply_perm(closed_mask, node_to_std_perm[nm]);
        auto it2 = canon_cache.find(std_m);
        if (it2 != canon_cache.end()) {
            canon_cache[closed_mask] = it2->second;
            return it2->second;
        }
        int u = __builtin_popcount(nm);
        u64 best = std_m;
        for (const auto& vm : sub_perms[u]) {
            u64 pm = apply_perm(std_m, vm);
            if (pm < best) best = pm;
        }
        auto it3 = orbit_id.find(best);
        int oid;
        if (it3 != orbit_id.end()) {
            oid = it3->second;
        } else {
            oid = (int)orbits.size();
            orbits.push_back(best);
            orbit_id[best] = oid;
        }
        canon_cache[std_m] = oid;
        canon_cache[closed_mask] = oid;
        return oid;
    }

    // Count how many distinct targets i have at least one non-forced edge S_{j->i} (with W_j not in X)
    int active_target_count(u64 X) const {
        int cnt = 0;
        for (int i = 0; i < n; ++i) {
            bool has = false;
            for (int j = 0; j < n; ++j) {
                if (j == i) continue;
                if (((X >> edge_idx[j][i]) & 1ULL) && !((X >> j) & 1ULL)) {
                    has = true;
                    break;
                }
            }
            if (has) cnt++;
        }
        return cnt;
    }

    void build(const std::string& prefix) {
        auto t0 = std::chrono::steady_clock::now();

        // Enumerate ALL closed sets X with U = {0..u-1} whose non-forced edges target <= m_targets distinct nodes!
        // Note: any subset of V_m = nodes U {edges targeting <= m_targets nodes} is covered, AND even richer:
        // we allow ANY subset T of <= m_targets targets (modulo S_u x S_{n-u} symmetry)!
        // Wait: to keep the system closed under cl(X u {a, b}), we generate elemental ineqs (X, a, b)
        // for ALL X in our orbit list and ALL pairs (a, b) such that cl(X u {a}), cl(X u {b}), cl(X u {a, b})
        // ALSO have active_target_count <= m_targets (or == full_mask)!
        // That includes ALL V_m inequalities AND ALSO cross-target inequalities whenever the union stays within m_targets!

        for (int u = 0; u < k; ++u) {
            u64 base = 0;
            for (int j = 0; j < u; ++j) base |= (1ULL << j) | out_mask[j];

            // Precompute non-empty target choices for each target i
            std::vector<std::vector<u64>> non_empty_choices(n);
            for (int i = 0; i < n; ++i) {
                std::vector<int> bits;
                for (int j = u; j < n; ++j)
                    if (j != i) bits.push_back(edge_idx[j][i]);
                int limit = (i < u) ? (1 << bits.size()) : ((1 << bits.size()) - 1);
                for (int sub = 1; sub < limit; ++sub) {
                    u64 mm = 0;
                    for (size_t b = 0; b < bits.size(); ++b)
                        if ((sub >> b) & 1) mm |= (1ULL << bits[b]);
                    non_empty_choices[i].push_back(mm);
                }
            }

            // Pick a subset T of targets of size <= m_targets.
            // To avoid duplicates under S_u x S_{n-u}, we only need to pick t_in in {0..min(u, m)}
            // and t_out in {0..min(n-u, m - t_in)} and set T = {0..t_in-1} U {u..u+t_out-1}!
            for (int t_in = 0; t_in <= std::min(u, m_targets); ++t_in) {
                for (int t_out = 0; t_out <= std::min(n - u, m_targets - t_in); ++t_out) {
                    std::vector<int> targets;
                    for (int i = 0; i < t_in; ++i) targets.push_back(i);
                    for (int i = 0; i < t_out; ++i) targets.push_back(u + i);

                    auto dfs = [&](auto& self, int idx, u64 cur) -> void {
                        if (idx == (int)targets.size()) {
                            get_or_add_orbit(cur);
                            return;
                        }
                        int tgt = targets[idx];
                        for (u64 mm : non_empty_choices[tgt]) {
                            self(self, idx + 1, cur | mm);
                        }
                    };
                    dfs(dfs, 0, base);
                }
            }
        }
        int full_oid = get_or_add_orbit(full_mask);
        int empty_oid = get_or_add_orbit(0);
        int node_oid = get_or_add_orbit(close(1ULL << 0));
        int edge_oid = get_or_add_orbit(close(1ULL << edge_idx[0][1]));

        int n_orbits = (int)orbits.size();
        auto t1 = std::chrono::steady_clock::now();
        std::cout << "(" << n << "," << k << "," << (n - 1) << ") [T_max=" << m_targets << "]: "
                  << n_orbits << " orbits in "
                  << std::chrono::duration<double>(t1 - t0).count() << "s\n" << std::flush;

        // Generate all unique elemental submodularity inequalities staying inside this orbit set!
        struct Ineq {
            int oX, o1, o2, o12;
            u64 X;
            int a, b;
        };
        struct KeyHash {
            size_t operator()(const std::pair<u64, u64>& p) const {
                return std::hash<u64>()(p.first) ^ (std::hash<u64>()(p.second) * 0x9e3779b97f4a7c15ULL);
            }
        };
        std::unordered_set<std::pair<u64, u64>, KeyHash> ineq_set;
        std::vector<Ineq> ineqs;

        // Helper: find orbit_id ONLY if already in orbit set
        auto find_orbit = [&](u64 cm) -> int {
            if (cm == full_mask) return full_oid;
            if (active_target_count(cm) > m_targets) return -1;
            return get_or_add_orbit(cm);
        };

        for (int oid_X = 0; oid_X < n_orbits; ++oid_X) {
            u64 X = orbits[oid_X];
            if (X == full_mask) continue;
            std::vector<int> absent;
            std::vector<u64> cl_v;
            std::vector<int> oid_v;
            for (int v = 0; v < nvars; ++v) {
                if (!((X >> v) & 1ULL)) {
                    u64 c = close(X | (1ULL << v));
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
                u64 c1 = cl_v[idx1];
                int o1 = oid_v[idx1];
                for (int idx2 = idx1 + 1; idx2 < m; ++idx2) {
                    u64 c2 = cl_v[idx2];
                    if (c1 == c2) continue;
                    int o2 = oid_v[idx2];
                    u64 c12 = close(c1 | c2);
                    int o12 = find_orbit(c12);
                    if (o12 < 0 || o12 == o1 || o12 == o2) continue;
                    int lo = std::min(o1, o2);
                    int hi = std::max(o1, o2);
                    std::pair<u64, u64> key{((u64)oid_X << 32) | (u32)lo, ((u64)hi << 32) | (u32)o12};
                    if (ineq_set.insert(key).second) {
                        ineqs.push_back({oid_X, lo, hi, o12, X, absent[idx1], absent[idx2]});
                    }
                }
            }
        }
        // Also add explicit monotonicity inequalities h(X) <= h(cl(X u {v})) because in a restricted
        // orbit set, the chain to full_mask might pass through omitted orbits!
        // Encode monotonicity h(X) <= h(Y) as (oX, oY, full_oid, full_oid)? No, better: write a separate mono file!
        std::unordered_set<u64> mono_set;
        std::vector<std::pair<int, int>> monos; // h(a) <= h(b)
        for (int oid_X = 0; oid_X < n_orbits; ++oid_X) {
            u64 X = orbits[oid_X];
            if (X == full_mask) continue;
            for (int v = 0; v < nvars; ++v) {
                if (!((X >> v) & 1ULL)) {
                    u64 c = close(X | (1ULL << v));
                    int oc = find_orbit(c);
                    if (oc >= 0 && oc != oid_X) {
                        u64 key = ((u64)oid_X << 32) | (u32)oc;
                        if (mono_set.insert(key).second) {
                            monos.push_back({oid_X, oc});
                        }
                    }
                }
            }
        }

        auto t2 = std::chrono::steady_clock::now();
        std::cout << "  " << ineqs.size() << " unique elemental ineqs + " << monos.size()
                  << " mono ineqs in " << std::chrono::duration<double>(t2 - t1).count() << "s\n" << std::flush;

        {
            std::ofstream f(prefix + "_meta.txt");
            f << n << " " << k << " " << orbits.size() << " " << ineqs.size() << " "
              << empty_oid << " " << full_oid << " " << node_oid << " " << edge_oid << " "
              << monos.size() << "\n";
        }
        {
            std::ofstream f(prefix + "_orbits.bin", std::ios::binary);
            f.write(reinterpret_cast<const char*>(orbits.data()), orbits.size() * sizeof(u64));
        }
        {
            std::ofstream f(prefix + "_ineqs.bin", std::ios::binary);
            std::vector<int32_t> buf;
            buf.reserve(ineqs.size() * 4);
            for (const auto& q : ineqs) {
                buf.push_back(q.oX);
                buf.push_back(q.o1);
                buf.push_back(q.o2);
                buf.push_back(q.o12);
            }
            f.write(reinterpret_cast<const char*>(buf.data()), buf.size() * sizeof(int32_t));
        }
        {
            std::ofstream f(prefix + "_monos.bin", std::ios::binary);
            std::vector<int32_t> buf;
            buf.reserve(monos.size() * 2);
            for (const auto& p : monos) {
                buf.push_back(p.first);
                buf.push_back(p.second);
            }
            f.write(reinterpret_cast<const char*>(buf.data()), buf.size() * sizeof(int32_t));
        }
        {
            std::ofstream f(prefix + "_witness.bin", std::ios::binary);
            for (const auto& q : ineqs) {
                f.write(reinterpret_cast<const char*>(&q.X), sizeof(u64));
                int32_t ab[2] = {q.a, q.b};
                f.write(reinterpret_cast<const char*>(ab), 2 * sizeof(int32_t));
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0] << " <n> <k> <m_targets> <out_prefix>\n";
        return 1;
    }
    int n = std::atoi(argv[1]);
    int k = std::atoi(argv[2]);
    int m = std::atoi(argv[3]);
    std::string prefix = argv[4];
    RestrictedSystem sys(n, k, m);
    sys.build(prefix);
    return 0;
}
