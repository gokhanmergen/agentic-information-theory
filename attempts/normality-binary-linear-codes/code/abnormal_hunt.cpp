#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

static inline uint64_t permute_xor64(uint64_t x, uint32_t m) {
    if (m & 1)  x = ((x & 0x5555555555555555ULL) << 1)  | ((x >> 1)  & 0x5555555555555555ULL);
    if (m & 2)  x = ((x & 0x3333333333333333ULL) << 2)  | ((x >> 2)  & 0x3333333333333333ULL);
    if (m & 4)  x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x >> 4)  & 0x0F0F0F0F0F0F0F0FULL);
    if (m & 8)  x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x >> 8)  & 0x00FF00FF00FF00FFULL);
    if (m & 16) x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFULL);
    if (m & 32) x = (x << 32) | (x >> 32);
    return x;
}

// Reusable scratch workspace for zero-allocation BFS (up to r <= 20)
struct BFSScratch {
    int r = 0;
    size_t V = 0;
    size_t W = 0;
    static constexpr int MAX_LAYERS = 24;
    std::vector<uint64_t> visited;
    std::vector<uint64_t> layers[MAX_LAYERS];
    std::vector<size_t> hi;
    std::vector<uint32_t> lo;

    void init(int r_) {
        r = r_;
        V = 1ULL << r;
        W = (r >= 6) ? (V >> 6) : 1;
        visited.resize(W);
        for (int i = 0; i < MAX_LAYERS; ++i) layers[i].resize(W);
        hi.reserve(64);
        lo.reserve(64);
    }

    // Returns covering radius R, or -1 if disconnected (not full rank)
    int run(const uint32_t* cols, int n, int skip = -1) {
        hi.clear();
        lo.clear();
        for (int i = 0; i < n; ++i) {
            if (i == skip) continue;
            uint32_t h = cols[i];
            if (h) {
                hi.push_back(h >> 6);
                lo.push_back(h & 63U);
            }
        }
        const int ng = (int)hi.size();
        std::memset(visited.data(), 0, W * sizeof(uint64_t));
        std::memset(layers[0].data(), 0, W * sizeof(uint64_t));
        visited[0] = 1ULL;
        layers[0][0] = 1ULL;
        size_t total = 1;
        int d = 0;
        while (total < V) {
            if (d + 1 >= MAX_LAYERS) return -1;
            uint64_t* cur = layers[d].data();
            uint64_t* nxt = layers[d + 1].data();
            std::memset(nxt, 0, W * sizeof(uint64_t));
            for (int g = 0; g < ng; ++g) {
                size_t hg = hi[g];
                uint32_t lg = lo[g];
                for (size_t w = 0; w < W; ++w) {
                    uint64_t fw = cur[w];
                    if (fw) nxt[w ^ hg] |= permute_xor64(fw, lg);
                }
            }
            size_t added = 0;
            for (size_t w = 0; w < W; ++w) {
                uint64_t nf = nxt[w] & ~visited[w];
                nxt[w] = nf;
                if (nf) {
                    visited[w] |= nf;
                    added += __builtin_popcountll(nf);
                }
            }
            if (added == 0) return -1;
            total += added;
            ++d;
        }
        return d;
    }

    // Compute exact N^(i) and number of (a,b) witness syndromes at top sum
    int exact_norm(int Rshort, uint32_t h_i, int* top_count = nullptr) const {
        if (Rshort < 0) return -1;
        size_t hi_i = h_i >> 6;
        uint32_t lo_i = h_i & 63U;
        for (int sum = 2 * Rshort; sum >= 0; --sum) {
            int a_min = std::max(0, sum - Rshort);
            int a_max = std::min(Rshort, sum / 2);
            int hits = 0;
            for (int a = a_min; a <= a_max; ++a) {
                int b = sum - a;
                const uint64_t* La = layers[a].data();
                const uint64_t* Lb = layers[b].data();
                for (size_t w = 0; w < W; ++w) {
                    uint64_t wa = La[w];
                    if (wa) {
                        uint64_t ov = wa & permute_xor64(Lb[w ^ hi_i], lo_i);
                        if (ov) {
                            if (!top_count) return 1 + sum;
                            hits += __builtin_popcountll(ov);
                        }
                    }
                }
            }
            if (hits > 0) {
                if (top_count) *top_count = hits;
                return 1 + sum;
            }
        }
        return 1;
    }
};

// Fast check of minimum distance <= 4
int min_dist_capped5(const uint32_t* cols, int n) {
    for (int i = 0; i < n; ++i) if (cols[i] == 0) return 1;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (cols[i] == cols[j]) return 2;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            uint32_t x = cols[i] ^ cols[j];
            for (int k = j + 1; k < n; ++k)
                if (cols[k] == x) return 3;
        }
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            uint32_t x = cols[i] ^ cols[j];
            for (int k = j + 1; k < n; ++k) {
                uint32_t y = x ^ cols[k];
                for (int l = k + 1; l < n; ++l)
                    if (cols[l] == y) return 4;
            }
        }
    return 5;
}

// =========================================================================
// MODE 1: Exhaustive/Sampled Double-Circulant & Quasi-Cyclic Scanner
// =========================================================================
static inline uint32_t rotl_r(uint32_t x, int s, int r) {
    uint32_t mask = (1U << r) - 1;
    s %= r;
    return ((x << s) | (x >> (r - s))) & mask;
}

void run_double_circulant(int r_min, int r_max, int nthreads) {
    std::cout << "=== DOUBLE-CIRCULANT [2r, r] SCANNER (r=" << r_min << ".." << r_max << ") ===\n" << std::flush;
    for (int r = r_min; r <= r_max; ++r) {
        const uint32_t mask = (1U << r) - 1;
        // Generate canonical circulant generators (min under cyclic rotation) with popcount >= 4
        std::vector<uint32_t> gens;
        if (r <= 17) {
            for (uint32_t g = 1; g <= mask; ++g) {
                if (__builtin_popcount(g) < 4) continue; // d <= 4 if wt(g) <= 3!
                // Check canonical under cyclic shift
                bool canon = true;
                uint32_t cur = g;
                for (int s = 1; s < r; ++s) {
                    cur = ((cur << 1) | (cur >> (r - 1))) & mask;
                    if (cur < g) { canon = false; break; }
                }
                if (canon) gens.push_back(g);
            }
        } else {
            std::mt19937 rng(1000 + r);
            int target = (r == 18) ? 8000 : (r == 19 ? 2000 : 500);
            for (int t = 0; t < target; ++t) {
                uint32_t g = rng() & mask;
                if (__builtin_popcount(g) >= 4) gens.push_back(g);
            }
        }

        std::atomic<size_t> idx(0);
        std::atomic<int> tested(0), unacc_orb1(0), unacc_orb2(0), abnormal(0), Rge4(0);
        std::mutex io_mtx;
        auto t0 = std::chrono::steady_clock::now();

        auto worker = [&]() {
            BFSScratch sc;
            sc.init(r);
            std::vector<uint32_t> cols(2 * r);
            for (int i = 0; i < r; ++i) cols[i] = 1U << i;
            while (true) {
                size_t k = idx.fetch_add(1);
                if (k >= gens.size()) break;
                uint32_t g = gens[k];
                for (int i = 0; i < r; ++i) cols[r + i] = rotl_r(g, i, r);
                int R = sc.run(cols.data(), 2 * r, -1);
                if (R < 0) continue;
                tested.fetch_add(1, std::memory_order_relaxed);
                if (R < 4) continue;
                Rge4.fetch_add(1, std::memory_order_relaxed);

                // Orbit 1: skip col 0 (in I_r)
                int R0 = sc.run(cols.data(), 2 * r, 0);
                if (R0 < 0) continue; // coloop (e.g. g doesn't cover row 0? Impossible if g!=0!)
                bool u0 = false;
                int N0 = -1;
                if (R0 >= R + 2) {
                    N0 = sc.exact_norm(R0, cols[0]);
                    if (N0 >= 2 * R + 2) { u0 = true; unacc_orb1.fetch_add(1); }
                }

                // Orbit 2: skip col r (in C)
                int R1 = sc.run(cols.data(), 2 * r, r);
                if (R1 < 0) continue;
                bool u1 = false;
                int N1 = -1;
                if (R1 >= R + 2) {
                    N1 = sc.exact_norm(R1, cols[r]);
                    if (N1 >= 2 * R + 2) { u1 = true; unacc_orb2.fetch_add(1); }
                }

                if (u0 && u1) {
                    abnormal.fetch_add(1);
                    std::lock_guard<std::mutex> lk(io_mtx);
                    std::cout << "!!! ABNORMAL DOUBLE-CIRCULANT FOUND !!! r=" << r
                              << " n=" << 2 * r << " g=0x" << std::hex << g << std::dec
                              << " R=" << R << " N0=" << N0 << " N1=" << N1 << "\n" << std::flush;
                } else if (u0 || u1) {
                    // Half of all coordinates are unacceptable!
                    if (N0 >= 2 * R + 3 || N1 >= 2 * R + 3 || (u0 && R1 >= R + 2) || (u1 && R0 >= R + 2)) {
                        std::lock_guard<std::mutex> lk(io_mtx);
                        std::cout << "  [HALF-UNACC] r=" << r << " g=0x" << std::hex << g << std::dec
                                  << " R=" << R << " R0=" << R0 << " N0=" << N0
                                  << " R1=" << R1 << " N1=" << N1 << "\n" << std::flush;
                    }
                }
            }
        };

        std::vector<std::thread> ths;
        for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "r=" << r << " [n=" << 2 * r << ", k=" << r << "]: tested=" << tested.load()
                  << " R>=4:" << Rge4.load()
                  << " orb0_unacc:" << unacc_orb1.load()
                  << " orb1_unacc:" << unacc_orb2.load()
                  << " ABNORMAL:" << abnormal.load()
                  << " (" << std::fixed << std::setprecision(2) << sec << "s)\n" << std::flush;
    }
}

// =========================================================================
// MODE 2: General Linear Code Simulated Annealing Hunter
// =========================================================================
struct EvalResult {
    bool valid = false;
    int R = -1;
    int min_N = 999;
    int max_N = 0;
    int num_unacc = 0;
    int num_jump2 = 0;
    int sum_N = 0;
    int min_Rshort = 999;
    int min_coord = 0;
    double score = -1e9;
    std::vector<int> Ns;
    std::vector<int> Rshorts;
};

EvalResult evaluate_code(BFSScratch& sc, const std::vector<uint32_t>& cols, int n) {
    EvalResult res;
    int R = sc.run(cols.data(), n, -1);
    if (R < 0) return res;
    res.R = R;
    res.Ns.resize(n);
    res.Rshorts.resize(n);

    int minN = 999, maxN = 0, unacc = 0, jump2 = 0, sumN = 0, minRs = 999, minC = 0;
    int near_hits = 0;
    for (int i = 0; i < n; ++i) {
        int Rs = sc.run(cols.data(), n, i);
        if (Rs < 0) return res; // coloop -> invalid!
        res.Rshorts[i] = Rs;
        if (Rs < minRs) minRs = Rs;
        if (Rs >= R + 2) ++jump2;
        int hits = 0;
        int Ni = sc.exact_norm(Rs, cols[i], &hits);
        res.Ns[i] = Ni;
        if (Ni < minN) { minN = Ni; minC = i; }
        if (Ni > maxN) maxN = Ni;
        if (Ni >= 2 * R + 2) ++unacc;
        if (Ni == 2 * R + 1) near_hits += std::min(hits, 100);
        sumN += Ni;
    }
    res.valid = true;
    res.min_N = minN;
    res.max_N = maxN;
    res.num_unacc = unacc;
    res.num_jump2 = jump2;
    res.sum_N = sumN;
    res.min_Rshort = minRs;
    res.min_coord = minC;

    // Smooth energy: maximize min_Delta, num_unacc, num_jump2, excess over 2R, and push R >= 4
    int min_delta = minN - (2 * R + 1); // >= 1 means ABNORMAL!!
    double s = 0.0;
    if (R >= 4) s += 500.0;
    else s += 100.0 * R;
    s += 10000.0 * min_delta;
    s += 250.0 * unacc;
    s += 60.0 * jump2;
    s += 12.0 * (sumN - 2 * R * n);
    s += 15.0 * (minRs - R);
    s += 0.05 * near_hits;
    // Slight preference for smaller R (tight covering!) once R >= 4
    if (R >= 4) s -= 8.0 * (R - 4);
    res.score = s;
    return res;
}

void run_sa_hunt(int r, int n, int nthreads, int seconds_budget) {
    std::cout << "=== GENERAL LINEAR SA HUNT: [n=" << n << ", k=" << (n - r) << ", r=" << r
              << "] threads=" << nthreads << " budget=" << seconds_budget << "s ===\n" << std::flush;

    const uint32_t mask = (1U << r) - 1;
    std::atomic<bool> stop(false);
    std::atomic<long long> total_evals(0);
    std::mutex best_mtx;

    int global_best_unacc = -1;
    int global_best_jump2 = -1;
    int global_best_min_delta = -99;
    double global_best_score = -1e18;

    auto t_start = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(987654321ULL + tid * 1000003ULL + r * 1009ULL + n * 37ULL);
        BFSScratch sc;
        sc.init(r);

        std::vector<uint32_t> cols(n);
        int restart = 0;

        while (!stop.load(std::memory_order_relaxed)) {
            ++restart;
            // Initialize a random valid code (with preference for d >= 5 if possible)
            for (int i = 0; i < r; ++i) cols[i] = 1U << i;
            for (int i = r; i < n; ++i) {
                uint32_t c = 0;
                for (int tries = 0; tries < 20; ++tries) {
                    c = 1 + (rng() % mask);
                    // ensure wt(c) >= 3 to avoid d<=3 with I_r
                    if (__builtin_popcount(c) >= 4) break;
                }
                cols[i] = c;
            }
            // Also sometimes randomize ALL columns
            if (restart % 3 == 0) {
                for (int i = 0; i < n; ++i) cols[i] = 1 + (rng() % mask);
            }

            EvalResult cur = evaluate_code(sc, cols, n);
            total_evals.fetch_add(1, std::memory_order_relaxed);
            int init_tries = 0;
            while (!cur.valid && init_tries < 50) {
                for (int i = r; i < n; ++i) cols[i] = 1 + (rng() % mask);
                cur = evaluate_code(sc, cols, n);
                total_evals.fetch_add(1, std::memory_order_relaxed);
                ++init_tries;
            }
            if (!cur.valid) continue;

            double temp = 120.0;
            double cool = 0.9992;
            int steps_per_restart = (r <= 11) ? 4000 : (r == 12 ? 2500 : 1200);

            for (int step = 0; step < steps_per_restart; ++step) {
                if ((step & 63) == 0) {
                    auto now = std::chrono::steady_clock::now();
                    if (std::chrono::duration<double>(now - t_start).count() >= seconds_budget) {
                        stop.store(true, std::memory_order_relaxed);
                        break;
                    }
                }

                // Choose move:
                // 40%: mutate a random column >= 0
                // 40%: targeted mutate of a currently acceptable column (or min_coord!)
                // 20%: mutate 2 columns simultaneously (escape local optimum)
                int move_type = rng() % 10;
                int c1 = -1, c2 = -1;
                uint32_t old1 = 0, old2 = 0;

                if (move_type < 4) {
                    c1 = rng() % n;
                    old1 = cols[c1];
                    if (rng() & 1) cols[c1] ^= (1U << (rng() % r));
                    else cols[c1] = 1 + (rng() % mask);
                } else if (move_type < 8) {
                    c1 = cur.min_coord;
                    old1 = cols[c1];
                    int fl = 1 + (rng() % 3);
                    if (rng() % 3 == 0) {
                        cols[c1] = 1 + (rng() % mask);
                    } else {
                        for (int f = 0; f < fl; ++f) cols[c1] ^= (1U << (rng() % r));
                    }
                } else {
                    c1 = rng() % n;
                    c2 = rng() % n;
                    if (c2 == c1) c2 = (c1 + 1) % n;
                    old1 = cols[c1];
                    old2 = cols[c2];
                    cols[c1] ^= (1U << (rng() % r));
                    cols[c2] ^= (1U << (rng() % r));
                }

                EvalResult nxt = evaluate_code(sc, cols, n);
                total_evals.fetch_add(1, std::memory_order_relaxed);

                bool accept = false;
                if (nxt.valid) {
                    double dE = nxt.score - cur.score;
                    if (dE >= 0) {
                        accept = true;
                    } else {
                        double p = std::exp(dE / temp);
                        double u = (rng() >> 11) * (1.0 / 9007199254740992.0);
                        if (u < p) accept = true;
                    }
                }

                if (accept) {
                    cur = std::move(nxt);
                    int min_delta = cur.min_N - (2 * cur.R + 1);
                    if (min_delta >= 1) {
                        std::lock_guard<std::mutex> lk(best_mtx);
                        std::cout << "\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n";
                        std::cout << "!!! ABNORMAL BINARY LINEAR CODE FOUND !!!\n";
                        std::cout << "[n=" << n << ", k=" << (n - r) << ", r=" << r << "] R=" << cur.R
                                  << " min_N=" << cur.min_N << " (2R+1=" << (2 * cur.R + 1) << ")\n";
                        std::cout << "H cols (hex):";
                        for (uint32_t h : cols) std::cout << " 0x" << std::hex << h;
                        std::cout << std::dec << "\nNs:";
                        for (int v : cur.Ns) std::cout << " " << v;
                        std::cout << "\nRshorts:";
                        for (int v : cur.Rshorts) std::cout << " " << v;
                        std::cout << "\n!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n" << std::flush;
                        stop.store(true);
                        return;
                    }
                    if (cur.num_unacc > global_best_unacc ||
                        (cur.num_unacc == global_best_unacc && cur.num_jump2 > global_best_jump2) ||
                        cur.score > global_best_score + 150.0) {
                        std::lock_guard<std::mutex> lk(best_mtx);
                        if (cur.num_unacc > global_best_unacc ||
                            (cur.num_unacc == global_best_unacc && cur.num_jump2 > global_best_jump2) ||
                            cur.score > global_best_score + 150.0) {
                            global_best_unacc = std::max(global_best_unacc, cur.num_unacc);
                            global_best_jump2 = std::max(global_best_jump2, cur.num_jump2);
                            global_best_min_delta = std::max(global_best_min_delta, min_delta);
                            global_best_score = std::max(global_best_score, cur.score);
                            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                            int dcap = min_dist_capped5(cols.data(), n);
                            std::cout << "[" << std::fixed << std::setprecision(1) << sec << "s, evals="
                                      << total_evals.load() << "] R=" << cur.R << " d>=" << dcap
                                      << " unacc=" << cur.num_unacc << "/" << n
                                      << " jump2=" << cur.num_jump2 << "/" << n
                                      << " minN=" << cur.min_N << " maxN=" << cur.max_N
                                      << " (2R+1=" << (2 * cur.R + 1) << ") minRs=" << cur.min_Rshort << "\n";
                            if (cur.num_unacc >= n / 2 || cur.num_jump2 >= n - 2) {
                                std::cout << "  cols:";
                                for (uint32_t h : cols) std::cout << " " << std::hex << h;
                                std::cout << std::dec << "\n  Ns:";
                                for (int v : cur.Ns) std::cout << " " << v;
                                std::cout << "\n  Rs:";
                                for (int v : cur.Rshorts) std::cout << " " << v;
                                std::cout << "\n";
                            }
                            std::cout << std::flush;
                        }
                    }
                } else {
                    cols[c1] = old1;
                    if (c2 >= 0) cols[c2] = old2;
                }
                temp = std::max(1.5, temp * cool);
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "DONE [n=" << n << ", k=" << (n - r) << ", r=" << r << "] in "
              << std::fixed << std::setprecision(1) << sec << "s, evals=" << total_evals.load()
              << " | best_unacc=" << global_best_unacc << "/" << n
              << " best_jump2=" << global_best_jump2 << "/" << n
              << " best_min_delta=" << global_best_min_delta << "\n" << std::flush;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " dc <r_min> <r_max> [threads=8]\n"
                  << "  " << argv[0] << " sa <r> <n> [threads=8] [seconds=20]\n";
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "dc") {
        int rmin = std::atoi(argv[2]);
        int rmax = std::atoi(argv[3]);
        int nt = (argc >= 5) ? std::atoi(argv[4]) : 8;
        run_double_circulant(rmin, rmax, nt);
    } else if (mode == "sa") {
        int r = std::atoi(argv[2]);
        int n = std::atoi(argv[3]);
        int nt = (argc >= 5) ? std::atoi(argv[4]) : 8;
        int sec = (argc >= 6) ? std::atoi(argv[5]) : 20;
        run_sa_hunt(r, n, nt, sec);
    }
    return 0;
}
