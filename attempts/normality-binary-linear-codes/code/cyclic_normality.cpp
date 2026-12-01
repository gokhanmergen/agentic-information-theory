#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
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

struct FastBFSResult {
    int R = -1;
    std::vector<std::vector<uint64_t>> layers;
};

// Fast hybrid push/pull parallel bitset BFS on F_2^r (r >= 6)
FastBFSResult run_fast_bfs(int r, const std::vector<uint32_t>& cols, int skip, bool store_layers, int nthreads) {
    assert(r >= 6 && r <= 30);
    const size_t V = 1ULL << r;
    const size_t W = V >> 6;

    std::vector<uint32_t> gens;
    gens.reserve(cols.size());
    for (int i = 0; i < (int)cols.size(); ++i) {
        if (i == skip) continue;
        if (cols[i] != 0) gens.push_back(cols[i]);
    }
    std::sort(gens.begin(), gens.end());
    gens.erase(std::unique(gens.begin(), gens.end()), gens.end());

    const int ng = (int)gens.size();
    std::vector<size_t> hi(ng);
    std::vector<uint32_t> lo(ng);
    for (int i = 0; i < ng; ++i) {
        hi[i] = gens[i] >> 6;
        lo[i] = gens[i] & 63U;
    }

    std::vector<uint64_t> visited(W, 0);
    std::vector<uint64_t> frontier(W, 0);
    std::vector<uint64_t> next_f(W, 0);
    visited[0] = 1ULL;
    frontier[0] = 1ULL;
    size_t total_visited = 1;

    std::vector<size_t> active_words = {0};
    FastBFSResult res;
    if (store_layers) res.layers.push_back(frontier);

    int depth = 0;
    while (total_visited < V) {
        size_t added = 0;
        size_t active_cnt = active_words.size();
        // Decide push vs pull
        // Push touches active_cnt * ng words; Pull touches W * (avg ~4..ng) words
        bool use_push = (active_cnt * 10 < W) && (total_visited * 2 < V);

        if (use_push) {
            std::vector<size_t> touched;
            touched.reserve(std::min(W, active_cnt * ng));
            for (size_t w : active_words) {
                uint64_t fw = frontier[w];
                for (int g = 0; g < ng; ++g) {
                    size_t dst = w ^ hi[g];
                    uint64_t bits = permute_xor64(fw, lo[g]) & ~visited[dst];
                    if (bits) {
                        if (next_f[dst] == 0) touched.push_back(dst);
                        next_f[dst] |= bits;
                    }
                }
            }
            active_words.clear();
            for (size_t w : touched) {
                uint64_t nf = next_f[w];
                visited[w] |= nf;
                added += __builtin_popcountll(nf);
                active_words.push_back(w);
            }
            // clear old frontier only on previous active words? Easier: swap and clear touched later
            // Wait: next_f has zeros outside touched, frontier still has old active words.
            // Cleanest: zero frontier on old words? We already overwrote active_words.
            // Let's zero frontier before swapping or just fill frontier=0 if W is small;
            // Wait: active_cnt < W/10, so zeroing frontier before overwriting active_words is O(active_cnt)!
            // Let's fix: store old_active, zero frontier[old], then swap.
            // Wait: we don't have old_active anymore! Just zero frontier[0..W-1] when W is small?
            // NO! Let's fix cleanly below!
        } else {
            // Parallel pull with early-break!
            int T = (W >= 4096 && nthreads > 1) ? nthreads : 1;
            std::vector<size_t> t_added(T, 0);
            std::vector<std::vector<size_t>> t_active(T);
            auto worker = [&](int tid) {
                size_t u0 = (W * tid) / T;
                size_t u1 = (W * (tid + 1)) / T;
                size_t loc_add = 0;
                for (size_t u = u0; u < u1; ++u) {
                    uint64_t need = ~visited[u];
                    if (!need) {
                        next_f[u] = 0;
                        continue;
                    }
                    uint64_t got = 0;
                    for (int g = 0; g < ng; ++g) {
                        uint64_t fw = frontier[u ^ hi[g]];
                        if (fw) {
                            got |= permute_xor64(fw, lo[g]) & need;
                            if (got == need) break;
                        }
                    }
                    next_f[u] = got;
                    if (got) {
                        loc_add += __builtin_popcountll(got);
                    }
                }
                t_added[tid] = loc_add;
            };
            if (T == 1) {
                worker(0);
            } else {
                std::vector<std::thread> threads;
                threads.reserve(T);
                for (int t = 0; t < T; ++t) threads.emplace_back(worker, t);
                for (auto& th : threads) th.join();
            }
            for (int t = 0; t < T; ++t) added += t_added[t];
            // Update visited
            auto upd_worker = [&](int tid) {
                size_t u0 = (W * tid) / T;
                size_t u1 = (W * (tid + 1)) / T;
                for (size_t u = u0; u < u1; ++u) {
                    visited[u] |= next_f[u];
                }
            };
            if (T == 1) {
                upd_worker(0);
            } else {
                std::vector<std::thread> threads;
                threads.reserve(T);
                for (int t = 0; t < T; ++t) threads.emplace_back(upd_worker, t);
                for (auto& th : threads) th.join();
            }
            active_words.resize(W); // mark as dense (no longer push)
        }

        if (added == 0) {
            res.R = -1;
            return res;
        }
        total_visited += added;
        ++depth;
        if (store_layers) res.layers.push_back(next_f);
        frontier.swap(next_f);
        // Zero next_f before next push iteration (in pull mode next_f is completely overwritten)
        if (use_push) {
            std::fill(next_f.begin(), next_f.end(), 0ULL);
        }
    }
    res.R = depth;
    return res;
}

// Re-implement cleanly so push never leaves stale bits in frontier!
FastBFSResult run_fast_bfs_clean(int r, const std::vector<uint32_t>& cols, int skip, bool store_layers, int nthreads) {
    assert(r >= 6 && r <= 30);
    const size_t V = 1ULL << r;
    const size_t W = V >> 6;

    std::vector<uint32_t> gens;
    gens.reserve(cols.size());
    for (int i = 0; i < (int)cols.size(); ++i) {
        if (i == skip) continue;
        if (cols[i] != 0) gens.push_back(cols[i]);
    }
    std::sort(gens.begin(), gens.end());
    gens.erase(std::unique(gens.begin(), gens.end()), gens.end());

    const int ng = (int)gens.size();
    std::vector<size_t> hi(ng);
    std::vector<uint32_t> lo(ng);
    for (int i = 0; i < ng; ++i) {
        hi[i] = gens[i] >> 6;
        lo[i] = gens[i] & 63U;
    }

    std::vector<uint64_t> visited(W, 0);
    std::vector<uint64_t> frontier(W, 0);
    std::vector<uint64_t> next_f(W, 0);
    visited[0] = 1ULL;
    frontier[0] = 1ULL;
    size_t total_visited = 1;

    std::vector<size_t> active_words = {0};
    bool is_sparse = true;
    FastBFSResult res;
    if (store_layers) res.layers.push_back(frontier);

    int depth = 0;
    while (total_visited < V) {
        size_t added = 0;
        bool use_push = is_sparse && (active_words.size() * 12 < W) && (total_visited * 2 < V);

        if (use_push) {
            std::vector<size_t> touched;
            touched.reserve(std::min(W, active_words.size() * ng));
            for (size_t w : active_words) {
                uint64_t fw = frontier[w];
                for (int g = 0; g < ng; ++g) {
                    size_t dst = w ^ hi[g];
                    uint64_t bits = permute_xor64(fw, lo[g]) & ~visited[dst];
                    if (bits) {
                        if (next_f[dst] == 0) touched.push_back(dst);
                        next_f[dst] |= bits;
                    }
                }
                frontier[w] = 0ULL; // clear old frontier cleanly!
            }
            for (size_t w : touched) {
                uint64_t nf = next_f[w];
                visited[w] |= nf;
                added += __builtin_popcountll(nf);
            }
            active_words.swap(touched);
            if (store_layers) res.layers.push_back(next_f);
            frontier.swap(next_f);
            // next_f is now all zeros because we cleared frontier[w] for every old active word!
        } else {
            is_sparse = false;
            int T = (W >= 4096 && nthreads > 1) ? nthreads : 1;
            std::vector<size_t> t_added(T, 0);
            auto worker = [&](int tid) {
                size_t u0 = (W * tid) / T;
                size_t u1 = (W * (tid + 1)) / T;
                size_t loc_add = 0;
                for (size_t u = u0; u < u1; ++u) {
                    uint64_t need = ~visited[u];
                    if (!need) {
                        next_f[u] = 0;
                        continue;
                    }
                    uint64_t got = 0;
                    for (int g = 0; g < ng; ++g) {
                        uint64_t fw = frontier[u ^ hi[g]];
                        if (fw) {
                            got |= permute_xor64(fw, lo[g]) & need;
                            if (got == need) break;
                        }
                    }
                    next_f[u] = got;
                    if (got) loc_add += __builtin_popcountll(got);
                }
                t_added[tid] = loc_add;
            };
            if (T == 1) {
                worker(0);
            } else {
                std::vector<std::thread> threads;
                threads.reserve(T);
                for (int t = 0; t < T; ++t) threads.emplace_back(worker, t);
                for (auto& th : threads) th.join();
            }
            for (int t = 0; t < T; ++t) added += t_added[t];
            auto upd_worker = [&](int tid) {
                size_t u0 = (W * tid) / T;
                size_t u1 = (W * (tid + 1)) / T;
                for (size_t u = u0; u < u1; ++u) {
                    visited[u] |= next_f[u];
                }
            };
            if (T == 1) {
                upd_worker(0);
            } else {
                std::vector<std::thread> threads;
                threads.reserve(T);
                for (int t = 0; t < T; ++t) threads.emplace_back(upd_worker, t);
                for (auto& th : threads) th.join();
            }
            if (store_layers) res.layers.push_back(next_f);
            frontier.swap(next_f);
        }

        if (added == 0) {
            res.R = -1;
            return res;
        }
        total_visited += added;
        ++depth;
    }
    res.R = depth;
    return res;
}

struct NormResult {
    int N = -1;
    int a = -1;
    int b = -1;
    uint32_t witness_s = 0;
};

NormResult compute_exact_norm(int r, const FastBFSResult& bfs, uint32_t h0, int nthreads) {
    NormResult nr;
    if (bfs.R < 0) return nr;
    const size_t W = 1ULL << (r - 6);
    const uint32_t lo = h0 & 63U;
    const size_t hi = h0 >> 6;
    const int Rs = bfs.R;

    for (int sum = 2 * Rs; sum >= 0; --sum) {
        int a_min = std::max(0, sum - Rs);
        int a_max = std::min(Rs, sum / 2);
        for (int a = a_min; a <= a_max; ++a) {
            int b = sum - a;
            const auto& La = bfs.layers[a];
            const auto& Lb = bfs.layers[b];
            int T = (W >= 4096 && nthreads > 1) ? nthreads : 1;
            std::atomic<bool> found(false);
            std::atomic<uint32_t> wit(0);
            auto worker = [&](int tid) {
                size_t u0 = (W * tid) / T;
                size_t u1 = (W * (tid + 1)) / T;
                for (size_t w = u0; w < u1; ++w) {
                    if (found.load(std::memory_order_relaxed)) return;
                    uint64_t wa = La[w];
                    if (wa) {
                        uint64_t hit = wa & permute_xor64(Lb[w ^ hi], lo);
                        if (hit) {
                            int bit = __builtin_ctzll(hit);
                            wit.store((uint32_t)((w << 6) | bit), std::memory_order_relaxed);
                            found.store(true, std::memory_order_relaxed);
                            return;
                        }
                    }
                }
            };
            if (T == 1) {
                worker(0);
            } else {
                std::vector<std::thread> threads;
                threads.reserve(T);
                for (int t = 0; t < T; ++t) threads.emplace_back(worker, t);
                for (auto& th : threads) th.join();
            }
            if (found.load()) {
                nr.N = 1 + sum;
                nr.a = a;
                nr.b = b;
                nr.witness_s = wit.load();
                return nr;
            }
        }
    }
    return nr;
}

std::vector<uint32_t> cyclic_cols(int n, int r, uint64_t g) {
    std::vector<uint32_t> cols(n);
    uint64_t cur = 1;
    uint64_t top = 1ULL << r;
    for (int j = 0; j < n; ++j) {
        cols[j] = (uint32_t)cur;
        cur <<= 1;
        if (cur & top) cur ^= g;
    }
    assert(cur == 1); // verify g divides x^n - 1!
    return cols;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <codes_file> [r_min=11] [r_max=28] [threads=8]\n";
        return 1;
    }
    std::string path = argv[1];
    int r_min = (argc >= 3) ? std::atoi(argv[2]) : 11;
    int r_max = (argc >= 4) ? std::atoi(argv[3]) : 28;
    int nthreads = (argc >= 5) ? std::atoi(argv[4]) : 8;

    struct CodeSpec { int n, r; uint64_t g; };
    std::vector<CodeSpec> codes;
    std::ifstream fin(path);
    int n, r;
    std::string ghex;
    while (fin >> n >> r >> ghex) {
        if (r < r_min || r > r_max) continue;
        uint64_t g = std::stoull(ghex, nullptr, 16);
        codes.push_back({n, r, g});
    }
    std::cout << "Loaded " << codes.size() << " cyclic codes (r in [" << r_min << ", " << r_max
              << "]), threads=" << nthreads << "\n" << std::flush;

    auto t_start = std::chrono::steady_clock::now();
    int cnt_Rle3 = 0, cnt_GS = 0, cnt_Rshort_ok = 0, cnt_hard_normal = 0, cnt_abnormal = 0;
    int done = 0;

    for (const auto& c : codes) {
        auto cols = cyclic_cols(c.n, c.r, c.g);
        int nt = (c.r >= 21) ? nthreads : 1;
        auto full = run_fast_bfs_clean(c.r, cols, -1, false, nt);
        assert(full.R >= 1);
        int R = full.R;

        if (R <= 3) {
            ++cnt_Rle3;
        } else if (c.n <= 2 * R + 1) {
            ++cnt_GS;
        } else {
            auto sh = run_fast_bfs_clean(c.r, cols, 0, false, nt);
            assert(sh.R >= R);
            if (sh.R <= R + 1) {
                ++cnt_Rshort_ok;
            } else {
                // Hard case! R_short >= R + 2 -> compute exact norm N^(0)
                auto sh_full = run_fast_bfs_clean(c.r, cols, 0, true, nt);
                assert(sh_full.R == sh.R);
                auto nr = compute_exact_norm(c.r, sh_full, cols[0], nt);
                // Sanity check: d(s) = min(a, b+1) <= R and d(s^h0) = min(b, a+1) <= R
                assert(std::min(nr.a, nr.b + 1) <= R);
                assert(std::min(nr.b, nr.a + 1) <= R);
                if (nr.N >= 2 * R + 2) {
                    ++cnt_abnormal;
                    std::cout << "!!! ABNORMAL CYCLIC CODE FOUND !!! "
                              << "n=" << c.n << " k=" << (c.n - c.r) << " r=" << c.r
                              << " g=0x" << std::hex << c.g << std::dec
                              << " R=" << R << " R_short=" << sh.R
                              << " N=" << nr.N << " (2R+1=" << (2 * R + 1) << ")"
                              << " witness=(a=" << nr.a << ", b=" << nr.b << ", s=0x"
                              << std::hex << nr.witness_s << std::dec << ")\n" << std::flush;
                } else {
                    ++cnt_hard_normal;
                    std::cout << "[HARD NORMAL] n=" << c.n << " k=" << (c.n - c.r) << " r=" << c.r
                              << " g=0x" << std::hex << c.g << std::dec
                              << " R=" << R << " R_short=" << sh.R
                              << " exact_N=" << nr.N << " <= 2R+1=" << (2 * R + 1)
                              << " (a=" << nr.a << ", b=" << nr.b << ")\n" << std::flush;
                }
            }
        }
        ++done;
        if (done % 50 == 0 || done == (int)codes.size() || c.r >= 26) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            if (done % 50 == 0 || done == (int)codes.size() || (c.r >= 27 && done % 10 == 0)) {
                std::cout << "Progress: " << done << "/" << codes.size()
                          << " (cur n=" << c.n << ", r=" << c.r << ", R=" << R << ") "
                          << std::fixed << std::setprecision(1) << sec << "s"
                          << " | R<=3:" << cnt_Rle3 << " GS:" << cnt_GS
                          << " Rshort<=R+1:" << cnt_Rshort_ok
                          << " HARD_NORMAL:" << cnt_hard_normal
                          << " ABNORMAL:" << cnt_abnormal << "\n" << std::flush;
            }
        }
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "\n=== FINAL SUMMARY (" << std::fixed << std::setprecision(2) << sec << "s) ===\n"
              << "Total checked: " << done << "\n"
              << "  R <= 3 (Hou 1990):          " << cnt_Rle3 << "\n"
              << "  n <= 2R + 1 (GS Thm 10):    " << cnt_GS << "\n"
              << "  R_short <= R + 1 (Lemma):   " << cnt_Rshort_ok << "\n"
              << "  R_short >= R + 2, NORMAL:   " << cnt_hard_normal << "\n"
              << "  ABNORMAL FOUND:             " << cnt_abnormal << "\n";
    return 0;
}
