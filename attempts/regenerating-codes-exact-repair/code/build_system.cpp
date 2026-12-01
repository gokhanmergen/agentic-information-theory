// Fast S_n-symmetry-reduced closure-lattice orbit and elemental Shannon inequality builder
// for (n, k, d = n - 1) exact-repair regenerating codes.
// Compile: clang++ -O3 -std=c++17 build_system.cpp -o build_system
// Usage:   ./build_system <n> <k> <out_prefix>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct System {
    int n, k, nvars;
    u64 full_mask;
    u64 node_bits;
    int edge_idx[8][8];
    u64 out_mask[8];
    u64 in_mask[8];

    // Subgroup permutations preserving {0..u-1}
    std::vector<std::vector<int>> sub_perms[8];
    // Standard perm mapping node_mask nm -> {0..u-1}
    std::vector<std::vector<int>> node_to_std_perm;

    std::vector<u64> orbits;
    std::unordered_map<u64, int> orbit_id;
    std::unordered_map<u64, int> canon_cache;

    System(int n_, int k_) : n(n_), k(k_), nvars(n_ * n_) {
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
        // Build sub_perms for u = 0..k-1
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
        // Build node_to_std_perm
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
            for (int j = 0; j < n; ++j) {
                if ((mask >> j) & 1ULL) mask |= out_mask[j];
            }
            for (int i = 0; i < n; ++i) {
                if (!((mask >> i) & 1ULL)) {
                    if ((mask & in_mask[i]) == in_mask[i]) mask |= (1ULL << i);
                }
            }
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

    int get_orbit_id(u64 closed_mask) {
        if (closed_mask == full_mask) return orbit_id[full_mask];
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
        int oid = orbit_id.at(best);
        canon_cache[std_m] = oid;
        canon_cache[closed_mask] = oid;
        return oid;
    }

    void build(const std::string& prefix) {
        auto t0 = std::chrono::steady_clock::now();

        // Enumerate closed sets with U = {0..u-1} for u = 0..k-1
        for (int u = 0; u < k; ++u) {
            u64 base = 0;
            for (int j = 0; j < u; ++j) base |= (1ULL << j) | out_mask[j];

            std::vector<std::vector<u64>> target_choices(n);
            for (int i = 0; i < n; ++i) {
                std::vector<int> bits;
                for (int j = u; j < n; ++j) {
                    if (j != i) bits.push_back(edge_idx[j][i]);
                }
                int limit = (i < u) ? (1 << bits.size()) : ((1 << bits.size()) - 1);
                for (int sub = 0; sub < limit; ++sub) {
                    u64 mm = 0;
                    for (size_t b = 0; b < bits.size(); ++b)
                        if ((sub >> b) & 1) mm |= (1ULL << bits[b]);
                    target_choices[i].push_back(mm);
                }
            }

            // Use recursive enumeration + visited bitset/set
            std::unordered_set<u64> seen_u;
            // Reserve rough size
            size_t total_comb = 1;
            for (int i = 0; i < n; ++i) total_comb *= target_choices[i].size();
            seen_u.reserve(total_comb);

            std::vector<u64> imgs;
            imgs.reserve(sub_perms[u].size());

            auto dfs = [&](auto& self, int i, u64 cur) -> void {
                if (i == n) {
                    if (seen_u.count(cur)) return;
                    u64 best = cur;
                    imgs.clear();
                    for (const auto& vm : sub_perms[u]) {
                        u64 pm = apply_perm(cur, vm);
                        imgs.push_back(pm);
                        if (pm < best) best = pm;
                    }
                    int oid = (int)orbits.size();
                    orbits.push_back(best);
                    orbit_id[best] = oid;
                    for (u64 pm : imgs) {
                        seen_u.insert(pm);
                        canon_cache[pm] = oid;
                    }
                    return;
                }
                for (u64 mm : target_choices[i]) {
                    self(self, i + 1, cur | mm);
                }
            };
            dfs(dfs, 0, base);
        }
        // Add full_mask
        int full_oid = (int)orbits.size();
        orbits.push_back(full_mask);
        orbit_id[full_mask] = full_oid;

        auto t1 = std::chrono::steady_clock::now();
        double dt1 = std::chrono::duration<double>(t1 - t0).count();
        std::cout << "(" << n << "," << k << "," << (n - 1) << "): " << orbits.size()
                  << " orbits in " << dt1 << "s\n" << std::flush;

        // Generate all unique elemental submodularity inequalities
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
        ineq_set.reserve(orbits.size() * 64);
        std::vector<Ineq> ineqs;
        ineqs.reserve(orbits.size() * 64);

        for (int oid_X = 0; oid_X < (int)orbits.size(); ++oid_X) {
            u64 X = orbits[oid_X];
            if (X == full_mask) continue;
            std::vector<int> absent;
            std::vector<u64> cl_v;
            std::vector<int> oid_v;
            for (int v = 0; v < nvars; ++v) {
                if (!((X >> v) & 1ULL)) {
                    absent.push_back(v);
                    u64 c = close(X | (1ULL << v));
                    cl_v.push_back(c);
                    oid_v.push_back(get_orbit_id(c));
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
                    int o12 = get_orbit_id(c12);
                    if (o12 == o1 || o12 == o2) continue;
                    int lo = std::min(o1, o2);
                    int hi = std::max(o1, o2);
                    std::pair<u64, u64> key{((u64)oid_X << 32) | (u32)lo, ((u64)hi << 32) | (u32)o12};
                    if (ineq_set.insert(key).second) {
                        ineqs.push_back({oid_X, lo, hi, o12, X, absent[idx1], absent[idx2]});
                    }
                }
            }
        }

        auto t2 = std::chrono::steady_clock::now();
        double dt2 = std::chrono::duration<double>(t2 - t1).count();
        std::cout << "  " << ineqs.size() << " unique elemental ineqs in " << dt2 << "s\n" << std::flush;

        // Write binary files for Python:
        // <prefix>_meta.txt: n k n_orbits n_ineqs empty_id full_id node_id edge_id
        int empty_id = orbit_id.at(0);
        int node_id = get_orbit_id(close(1ULL << 0));
        int edge_id = get_orbit_id(close(1ULL << edge_idx[0][1]));

        {
            std::ofstream f(prefix + "_meta.txt");
            f << n << " " << k << " " << orbits.size() << " " << ineqs.size() << " "
              << empty_id << " " << full_oid << " " << node_id << " " << edge_id << "\n";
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
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " <n> <k> <out_prefix>\n";
        return 1;
    }
    int n = std::atoi(argv[1]);
    int k = std::atoi(argv[2]);
    std::string prefix = argv[3];
    System sys(n, k);
    sys.build(prefix);
    return 0;
}
