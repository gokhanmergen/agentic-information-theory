#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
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

FastBFSResult run_bfs(int r, const std::vector<uint32_t>& cols, int skip, bool store_layers) {
    const size_t V = 1ULL << r;
    const size_t W = (r >= 6) ? (V >> 6) : 1;
    std::vector<size_t> hi;
    std::vector<uint32_t> lo;
    for (int i = 0; i < (int)cols.size(); ++i) {
        if (i == skip || cols[i] == 0) continue;
        hi.push_back(cols[i] >> 6);
        lo.push_back(cols[i] & 63U);
    }
    const int ng = (int)hi.size();
    std::vector<uint64_t> visited(W, 0), frontier(W, 0), next_f(W, 0);
    visited[0] = 1ULL;
    frontier[0] = 1ULL;
    size_t total = 1;
    FastBFSResult res;
    if (store_layers) res.layers.push_back(frontier);
    int depth = 0;
    while (total < V) {
        std::fill(next_f.begin(), next_f.end(), 0ULL);
        for (int g = 0; g < ng; ++g) {
            size_t hg = hi[g];
            uint32_t lg = lo[g];
            for (size_t w = 0; w < W; ++w) {
                uint64_t fw = frontier[w];
                if (fw) next_f[w ^ hg] |= permute_xor64(fw, lg);
            }
        }
        size_t added = 0;
        for (size_t w = 0; w < W; ++w) {
            uint64_t nf = next_f[w] & ~visited[w];
            next_f[w] = nf;
            if (nf) {
                visited[w] |= nf;
                added += __builtin_popcountll(nf);
            }
        }
        if (added == 0) { res.R = -1; return res; }
        total += added;
        ++depth;
        if (store_layers) res.layers.push_back(next_f);
        frontier.swap(next_f);
    }
    res.R = depth;
    return res;
}

int exact_norm(int r, const FastBFSResult& bfs, uint32_t h0) {
    const size_t W = 1ULL << (r - 6);
    size_t hi0 = h0 >> 6;
    uint32_t lo0 = h0 & 63U;
    int Rs = bfs.R;
    for (int sum = 2 * Rs; sum >= 0; --sum) {
        int a_min = std::max(0, sum - Rs);
        int a_max = std::min(Rs, sum / 2);
        for (int a = a_min; a <= a_max; ++a) {
            int b = sum - a;
            const auto& La = bfs.layers[a];
            const auto& Lb = bfs.layers[b];
            for (size_t w = 0; w < W; ++w) {
                uint64_t wa = La[w];
                if (wa && (wa & permute_xor64(Lb[w ^ hi0], lo0))) return 1 + sum;
            }
        }
    }
    return 1;
}

#include <mutex>

int main(int argc, char** argv) {
    if (argc < 2) return 1;
    int nthreads = (argc >= 3) ? std::atoi(argv[2]) : 8;
    std::ifstream fin(argv[1]);
    struct Item { std::string label; int n, r; std::vector<uint32_t> cols; };
    std::vector<Item> items;
    std::string line;
    while (std::getline(fin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        Item it;
        iss >> it.label >> it.n >> it.r;
        it.cols.resize(it.n);
        for (int i = 0; i < it.n; ++i) iss >> std::hex >> it.cols[i];
        items.push_back(std::move(it));
    }
    std::atomic<size_t> next_idx(0);
    std::atomic<int> rle3(0), gs(0), rsh_ok(0), hard_norm(0), abn(0);
    std::mutex io_mtx;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&]() {
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= items.size()) break;
            const auto& it = items[idx];
            auto full = run_bfs(it.r, it.cols, -1, false);
            assert(full.R >= 1);
            int R = full.R;
            if (R <= 3) { rle3.fetch_add(1); continue; }
            if (it.n <= 2 * R + 1) { gs.fetch_add(1); continue; }
            auto sh = run_bfs(it.r, it.cols, 0, false);
            assert(sh.R >= R);
            if (sh.R <= R + 1) { rsh_ok.fetch_add(1); continue; }
            auto shf = run_bfs(it.r, it.cols, 0, true);
            int N0 = exact_norm(it.r, shf, it.cols[0]);
            std::lock_guard<std::mutex> lk(io_mtx);
            if (N0 >= 2 * R + 2) {
                abn.fetch_add(1);
                std::cout << "!!! ABNORMAL TRANSITIVE CODE !!! " << it.label << " n=" << it.n
                          << " r=" << it.r << " R=" << R << " Rs=" << sh.R << " N0=" << N0 << "\n" << std::flush;
            } else {
                hard_norm.fetch_add(1);
                if (hard_norm.load() <= 25) {
                    std::cout << "[HARD NORMAL] " << it.label << " n=" << it.n << " k=" << (it.n - it.r)
                              << " r=" << it.r << " R=" << R << " Rs=" << sh.R << " exact_N=" << N0
                              << " <= 2R+1=" << (2 * R + 1) << "\n" << std::flush;
                }
            }
        }
    };
    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "DONE " << items.size() << " transitive codes in " << std::fixed << std::setprecision(2)
              << sec << "s | R<=3:" << rle3.load() << " GS:" << gs.load()
              << " Rshort<=R+1:" << rsh_ok.load()
              << " HARD_NORMAL:" << hard_norm.load() << " ABNORMAL:" << abn.load() << "\n";
    return 0;
}
