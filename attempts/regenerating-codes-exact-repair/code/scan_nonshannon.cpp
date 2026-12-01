// Fast C++ Ingleton & Zhang-Yeung violation finder for S_n-symmetric polymatroids
// on V_m = {W_0..W_{n-1}} U {S_{j->i} : i < m}.
// Reads orbits from <prefix>_orbits.bin and current h vector from <h_file> (float64 array),
// and outputs the most violated Ingleton and Zhang-Yeung 4-tuples (as sparse orbit-index rows).
//
// Compile: clang++ -O3 -std=c++17 scan_nonshannon.cpp -o scan_nonshannon
// Usage:   ./scan_nonshannon <prefix> <m_targets> <h_bin> <mode: ing|zy> <out_rows_txt> [restarts]

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct Scanner {
    int n, k, m_targets, nvars;
    int n_orb, empty_oid, full_oid;
    u64 full_mask, node_bits;
    int edge_idx[8][8];
    u64 out_mask[8], in_mask[8];
    std::vector<int> vm_vars; // variables in V_m

    std::vector<std::vector<int>> sub_perms[8];
    std::vector<std::vector<int>> node_to_std_perm;
    std::unordered_map<u64, int> orbit_id;
    std::unordered_map<u64, int> canon_cache;
    std::vector<double> h;

    void load(const std::string& prefix, int m_, const std::string& h_file) {
        m_targets = m_;
        {
            std::ifstream f(prefix + "_meta.txt");
            int n_ineq, node_oid, edge_oid;
            f >> n >> k >> n_orb >> n_ineq >> empty_oid >> full_oid >> node_oid >> edge_oid;
        }
        nvars = n * n;
        full_mask = (1ULL << nvars) - 1ULL;
        node_bits = (1ULL << n) - 1ULL;
        for (int i = 0; i < 8; ++i) {
            out_mask[i] = in_mask[i] = 0;
            for (int j = 0; j < 8; ++j) edge_idx[i][j] = -1;
        }
        int idx = n;
        for (int j = 0; j < n; ++j)
            for (int i = 0; i < n; ++i)
                if (i != j) {
                    edge_idx[j][i] = idx;
                    out_mask[j] |= (1ULL << idx);
                    in_mask[i] |= (1ULL << idx);
                    idx++;
                }

        for (int i = 0; i < n; ++i) vm_vars.push_back(i);
        for (int i = 0; i < m_targets; ++i)
            for (int j = 0; j < n; ++j)
                if (j != i) vm_vars.push_back(edge_idx[j][i]);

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

        std::vector<u64> orbits(n_orb);
        {
            std::ifstream f(prefix + "_orbits.bin", std::ios::binary);
            f.read(reinterpret_cast<char*>(orbits.data()), n_orb * sizeof(u64));
        }
        orbit_id.reserve(n_orb * 2);
        for (int i = 0; i < n_orb; ++i) orbit_id[orbits[i]] = i;

        h.resize(n_orb);
        {
            std::ifstream f(h_file, std::ios::binary);
            f.read(reinterpret_cast<char*>(h.data()), n_orb * sizeof(double));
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

    int get_oid(u64 mask) {
        u64 cm = close(mask);
        if (cm == full_mask) return full_oid;
        auto it = canon_cache.find(cm);
        if (it != canon_cache.end()) return it->second;
        int nm = (int)(cm & node_bits);
        u64 std_m = apply_perm(cm, node_to_std_perm[nm]);
        auto it2 = canon_cache.find(std_m);
        if (it2 != canon_cache.end()) {
            canon_cache[cm] = it2->second;
            return it2->second;
        }
        int u = __builtin_popcount(nm);
        u64 best = std_m;
        for (const auto& vm : sub_perms[u]) {
            u64 pm = apply_perm(std_m, vm);
            if (pm < best) best = pm;
        }
        auto it3 = orbit_id.find(best);
        if (it3 == orbit_id.end()) return -1;
        int oid = it3->second;
        canon_cache[std_m] = oid;
        canon_cache[cm] = oid;
        return oid;
    }

    inline double eval_h(u64 mask) {
        int oid = get_oid(mask);
        if (oid < 0) return 1e9; // shouldn't happen for subsets of V_m
        return h[oid];
    }

    // Ing(A, B; C, D) = h(AB)+h(AC)+h(AD)+h(BC)+h(BD) - h(A)-h(B)-h(CD)-h(ABC)-h(ABD) >= 0
    // Violation if < 0.
    inline double eval_ing(u64 A, u64 B, u64 C, u64 D) {
        return eval_h(A | B) + eval_h(A | C) + eval_h(A | D) + eval_h(B | C) + eval_h(B | D)
             - eval_h(A) - eval_h(B) - eval_h(C | D) - eval_h(A | B | C) - eval_h(A | B | D);
    }

    // ZY(A, B; C, D): 2 I(C;D) <= I(A;B) + I(A;CD) + 3 I(C;D|A) + I(C;D|B)
    // RHS - LHS = -h(A) - 2h(C) - 2h(D) - h(AB) + 3h(AC) + 3h(AD) + h(BC) + h(BD) + 3h(CD) - 4h(ACD) - h(BCD) >= 0
    // Violation if < 0.
    inline double eval_zy(u64 A, u64 B, u64 C, u64 D) {
        return -eval_h(A) - 2.0 * eval_h(C) - 2.0 * eval_h(D) - eval_h(A | B)
               + 3.0 * eval_h(A | C) + 3.0 * eval_h(A | D)
               + eval_h(B | C) + eval_h(B | D) + 3.0 * eval_h(C | D)
               - 4.0 * eval_h(A | C | D) - eval_h(B | C | D);
    }

    struct Violation {
        double val;
        u64 A, B, C, D;
    };

    void run(const std::string& mode, const std::string& out_file, int restarts) {
        bool is_zy = (mode == "zy");
        auto eval = [&](u64 A, u64 B, u64 C, u64 D) {
            return is_zy ? eval_zy(A, B, C, D) : eval_ing(A, B, C, D);
        };

        std::vector<Violation> viols;
        double min_val = 1e9;

        // 1. Exhaustive scan over singletons and pairs of vm_vars (if small enough)
        int nv = (int)vm_vars.size();
        std::vector<u64> atoms;
        for (int v : vm_vars) atoms.push_back(1ULL << v);
        // Add pairs of edges/nodes (deduplicated by closure)
        std::unordered_map<u64, bool> seen_atom;
        std::vector<u64> cands;
        for (u64 m : atoms) {
            u64 cm = close(m);
            if (cm != full_mask && !seen_atom[cm]) { seen_atom[cm] = true; cands.push_back(m); }
        }
        for (int i = 0; i < nv; ++i) {
            for (int j = i + 1; j < nv; ++j) {
                u64 m = (1ULL << vm_vars[i]) | (1ULL << vm_vars[j]);
                u64 cm = close(m);
                if (cm != full_mask && !seen_atom[cm]) { seen_atom[cm] = true; cands.push_back(m); }
            }
        }

        // First scan ALL 4-tuples of singletons (nv^4 is tiny: ~13^4 = 28k!)
        for (int a = 0; a < nv; ++a) {
            u64 mA = 1ULL << vm_vars[a];
            for (int b = (is_zy ? 0 : a + 1); b < nv; ++b) {
                if (b == a) continue;
                u64 mB = 1ULL << vm_vars[b];
                for (int c = 0; c < nv; ++c) {
                    if (c == a || c == b) continue;
                    u64 mC = 1ULL << vm_vars[c];
                    for (int d = c + 1; d < nv; ++d) {
                        if (d == a || d == b) continue;
                        u64 mD = 1ULL << vm_vars[d];
                        double v = eval(mA, mB, mC, mD);
                        if (v < min_val) min_val = v;
                        if (v < -1e-7) viols.push_back({v, mA, mB, mC, mD});
                    }
                }
            }
        }

        // 2. Guided local search (coordinate descent with random restarts) over ALL subsets of V_m!
        std::mt19937_64 rng(42);
        std::uniform_int_distribution<int> dist_sz(1, std::min(5, nv));
        std::uniform_int_distribution<int> dist_v(0, nv - 1);

        auto rand_sub = [&]() {
            u64 m = 0;
            int sz = dist_sz(rng);
            for (int i = 0; i < sz; ++i) m |= (1ULL << vm_vars[dist_v(rng)]);
            return m;
        };

        for (int r = 0; r < restarts; ++r) {
            u64 S[4] = {rand_sub(), rand_sub(), rand_sub(), rand_sub()};
            double cur = eval(S[0], S[1], S[2], S[3]);
            bool improved = true;
            int steps = 0;
            while (improved && steps < 30) {
                improved = false;
                steps++;
                double best_v = cur;
                int best_k = -1, best_b = -1;
                for (int k_idx = 0; k_idx < 4; ++k_idx) {
                    for (int vi = 0; vi < nv; ++vi) {
                        u64 bit = 1ULL << vm_vars[vi];
                        S[k_idx] ^= bit;
                        double v = eval(S[0], S[1], S[2], S[3]);
                        S[k_idx] ^= bit;
                        if (v < best_v - 1e-10) {
                            best_v = v;
                            best_k = k_idx;
                            best_b = vm_vars[vi];
                        }
                    }
                }
                if (best_k >= 0) {
                    S[best_k] ^= (1ULL << best_b);
                    cur = best_v;
                    improved = true;
                }
            }
            if (cur < min_val) min_val = cur;
            if (cur < -1e-7) {
                viols.push_back({cur, S[0], S[1], S[2], S[3]});
            }
        }

        std::sort(viols.begin(), viols.end(), [](const Violation& x, const Violation& y) {
            return x.val < y.val;
        });

        std::cout << "mode=" << mode << " min_val=" << min_val << " num_viols=" << viols.size() << "\n";

        // Write unique orbit-level linear constraints (sum c_i h_i <= 0, i.e. -eval <= 0)
        std::ofstream out(out_file);
        std::unordered_map<std::string, bool> seen_row;
        int written = 0;
        for (const auto& vl : viols) {
            if (written >= 200) break;
            std::unordered_map<int, int> coeffs;
            auto add = [&](u64 mask, int c) {
                int oid = get_oid(mask);
                coeffs[oid] += c;
            };
            // We want LHS <= 0 corresponding to -eval(A,B,C,D) <= 0
            if (!is_zy) {
                // -Ing <= 0:
                add(vl.A | vl.B, -1); add(vl.A | vl.C, -1); add(vl.A | vl.D, -1);
                add(vl.B | vl.C, -1); add(vl.B | vl.D, -1);
                add(vl.A, +1); add(vl.B, +1); add(vl.C | vl.D, +1);
                add(vl.A | vl.B | vl.C, +1); add(vl.A | vl.B | vl.D, +1);
            } else {
                // -ZY <= 0:
                add(vl.A, +1); add(vl.C, +2); add(vl.D, +2); add(vl.A | vl.B, +1);
                add(vl.A | vl.C, -3); add(vl.A | vl.D, -3);
                add(vl.B | vl.C, -1); add(vl.B | vl.D, -1); add(vl.C | vl.D, -3);
                add(vl.A | vl.C | vl.D, +4); add(vl.B | vl.C | vl.D, +1);
            }
            std::vector<std::pair<int, int>> terms;
            for (auto& kv : coeffs) if (kv.second != 0) terms.push_back(kv);
            std::sort(terms.begin(), terms.end());
            std::string key;
            for (auto& kv : terms) key += std::to_string(kv.first) + ":" + std::to_string(kv.second) + ",";
            if (seen_row[key]) continue;
            seen_row[key] = true;
            out << vl.val << " " << vl.A << " " << vl.B << " " << vl.C << " " << vl.D << " " << terms.size();
            for (auto& kv : terms) out << " " << kv.first << " " << kv.second;
            out << "\n";
            written++;
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: " << argv[0] << " <prefix> <m_targets> <h_bin> <ing|zy> <out_txt> [restarts]\n";
        return 1;
    }
    Scanner sc;
    sc.load(argv[1], std::atoi(argv[2]), argv[3]);
    int restarts = (argc >= 7) ? std::atoi(argv[6]) : 2000;
    sc.run(argv[4], argv[5], restarts);
    return 0;
}
