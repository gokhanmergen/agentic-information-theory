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

    // Run BFS up to max_depth (or full if max_depth < 0). Returns R or -1 if disconnected/stopped.
    int run(const uint32_t* cols, int n, int skip = -1, int max_depth = -1) {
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
            if (max_depth >= 0 && d >= max_depth) return d;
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

    // Collect all columns NOT in ball of radius `rad` around 0 using cols \ {skip}
    void get_allowed_cols(const uint32_t* cols, int n, int skip, int rad, std::vector<uint32_t>& out) {
        run(cols, n, skip, rad);
        out.clear();
        for (size_t w = 0; w < W; ++w) {
            uint64_t av = ~visited[w];
            while (av) {
                int b = __builtin_ctzll(av);
                out.push_back((uint32_t)((w << 6) | b));
                av &= av - 1;
            }
        }
    }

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
    int min_wt_d = 99;
    double score = -1e18;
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
    int min_wi = 99;
    for (int i = 0; i < n; ++i) {
        int Rs = sc.run(cols.data(), n, i);
        if (Rs < 0) return res; // coloop!
        // Also find exact w_i = 1 + d^{(-i)}(h_i)!!
        int wi = 99;
        uint32_t hi_c = cols[i];
        size_t w_idx = hi_c >> 6;
        uint64_t bit = 1ULL << (hi_c & 63U);
        for (int d = 0; d <= Rs; ++d) {
            if (sc.layers[d][w_idx] & bit) { wi = d + 1; break; }
        }
        if (wi < min_wi) min_wi = wi;

        res.Rshorts[i] = Rs;
        if (Rs < minRs) minRs = Rs;
        if (Rs >= R + 2) ++jump2;
        int hits = 0;
        int Ni = sc.exact_norm(Rs, cols[i], &hits);
        res.Ns[i] = Ni;
        if (Ni < minN) { minN = Ni; minC = i; }
        if (Ni > maxN) maxN = Ni;
        if (Ni >= 2 * R + 2) ++unacc;
        if (Ni == 2 * R + 1) near_hits += std::min(hits, 64);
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
    res.min_wt_d = min_wi;

    int min_delta = minN - (2 * R + 1);
    double s = 0.0;
    if (R >= 4) s += 600.0;
    else s += 100.0 * R;
    s += 15000.0 * min_delta;
    s += 300.0 * unacc;
    s += 65.0 * jump2;
    s += 15.0 * (sumN - 2 * R * n);
    s += 25.0 * (minRs - R);
    s += 0.08 * near_hits;
    // Prefer tight covering (smaller R once R >= 4) and d <= 2R - 2!
    if (R >= 4) {
        s -= 15.0 * (R - 4);
        if (min_wi >= 2 * R - 1) s -= 400.0; // Hou 1991 guarantees normal!
    }
    res.score = s;
    return res;
}

// Build a random code with d >= min_d (rad = min_d - 2)
bool build_random_d_code(BFSScratch& sc, int r, int n, int min_d, std::mt19937_64& rng, std::vector<uint32_t>& cols) {
    cols.clear();
    // Start with I_r (first r columns) -> guarantees full rank r
    for (int i = 0; i < r; ++i) cols.push_back(1U << i);
    std::vector<uint32_t> allowed;
    int rad = min_d - 2; // to keep d >= min_d, new column cannot be in ball of radius min_d - 2
    for (int i = r; i < n; ++i) {
        sc.get_allowed_cols(cols.data(), (int)cols.size(), -1, rad, allowed);
        if (allowed.empty()) return false;
        uint32_t pick = allowed[rng() % allowed.size()];
        cols.push_back(pick);
    }
    return true;
}

void run_d5_sa_hunt(int r, int n, int min_d, int nthreads, int seconds_budget) {
    std::cout << "=== CONSTRAINED d>=" << min_d << " SA HUNT: [n=" << n << ", k=" << (n - r)
              << ", r=" << r << "] threads=" << nthreads << " budget=" << seconds_budget << "s ===\n" << std::flush;

    std::atomic<bool> stop(false);
    std::atomic<long long> total_evals(0);
    std::mutex best_mtx;
    int global_best_unacc = -1;
    int global_best_jump2 = -1;
    int global_best_min_delta = -99;
    double global_best_score = -1e18;
    int rad = min_d - 2;

    auto t_start = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(31415926535ULL + tid * 999983ULL + r * 10007ULL + n * 101ULL + min_d * 17ULL);
        BFSScratch sc;
        sc.init(r);
        std::vector<uint32_t> cols;
        std::vector<uint32_t> allowed;

        while (!stop.load(std::memory_order_relaxed)) {
            if (!build_random_d_code(sc, r, n, min_d, rng, cols)) {
                auto now = std::chrono::steady_clock::now();
                if (std::chrono::duration<double>(now - t_start).count() >= seconds_budget) {
                    stop.store(true);
                    break;
                }
                continue;
            }
            EvalResult cur = evaluate_code(sc, cols, n);
            total_evals.fetch_add(1, std::memory_order_relaxed);
            if (!cur.valid) continue;

            double temp = 140.0;
            double cool = 0.9988;
            int steps = (r <= 11) ? 3000 : (r == 12 ? 1800 : 900);

            for (int step = 0; step < steps; ++step) {
                if ((step & 31) == 0) {
                    auto now = std::chrono::steady_clock::now();
                    if (std::chrono::duration<double>(now - t_start).count() >= seconds_budget) {
                        stop.store(true);
                        break;
                    }
                }

                // Pick a column to replace while STRICTLY preserving d >= min_d!
                int c1 = (rng() % 2 == 0) ? cur.min_coord : (int)(rng() % n);
                uint32_t old1 = cols[c1];
                sc.get_allowed_cols(cols.data(), n, c1, rad, allowed);
                if (allowed.empty()) continue;

                // Pick a new allowed column (occasionally sample best of 4!)
                uint32_t new1 = allowed[rng() % allowed.size()];
                if (new1 == old1) continue;
                cols[c1] = new1;

                EvalResult nxt = evaluate_code(sc, cols, n);
                total_evals.fetch_add(1, std::memory_order_relaxed);

                bool accept = false;
                if (nxt.valid) {
                    double dE = nxt.score - cur.score;
                    if (dE >= 0) accept = true;
                    else {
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
                        std::cout << "[n=" << n << ", k=" << (n - r) << ", r=" << r << ", d=" << cur.min_wt_d
                                  << "] R=" << cur.R << " min_N=" << cur.min_N << " (2R+1=" << (2 * cur.R + 1) << ")\n";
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
                        cur.score > global_best_score + 200.0) {
                        std::lock_guard<std::mutex> lk(best_mtx);
                        if (cur.num_unacc > global_best_unacc ||
                            (cur.num_unacc == global_best_unacc && cur.num_jump2 > global_best_jump2) ||
                            cur.score > global_best_score + 200.0) {
                            global_best_unacc = std::max(global_best_unacc, cur.num_unacc);
                            global_best_jump2 = std::max(global_best_jump2, cur.num_jump2);
                            global_best_min_delta = std::max(global_best_min_delta, min_delta);
                            global_best_score = std::max(global_best_score, cur.score);
                            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
                            std::cout << "[" << std::fixed << std::setprecision(1) << sec << "s, evals="
                                      << total_evals.load() << "] R=" << cur.R << " d=" << cur.min_wt_d
                                      << " unacc=" << cur.num_unacc << "/" << n
                                      << " jump2=" << cur.num_jump2 << "/" << n
                                      << " minN=" << cur.min_N << " maxN=" << cur.max_N
                                      << " (2R+1=" << (2 * cur.R + 1) << ") minRs=" << cur.min_Rshort << "\n";
                            if (cur.num_unacc >= 5 || cur.num_jump2 >= n - 2) {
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
                }
                temp = std::max(2.0, temp * cool);
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "DONE d>=" << min_d << " [n=" << n << ", k=" << (n - r) << ", r=" << r << "] in "
              << std::fixed << std::setprecision(1) << sec << "s, evals=" << total_evals.load()
              << " | best_unacc=" << global_best_unacc << "/" << n
              << " best_jump2=" << global_best_jump2 << "/" << n
              << " best_min_delta=" << global_best_min_delta << "\n" << std::flush;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " <r> <n> <min_d> [threads=8] [seconds=20]\n";
        return 1;
    }
    int r = std::atoi(argv[1]);
    int n = std::atoi(argv[2]);
    int min_d = std::atoi(argv[3]);
    int nt = (argc >= 5) ? std::atoi(argv[4]) : 8;
    int sec = (argc >= 6) ? std::atoi(argv[5]) : 20;
    run_d5_sa_hunt(r, n, min_d, nt, sec);
    return 0;
}
