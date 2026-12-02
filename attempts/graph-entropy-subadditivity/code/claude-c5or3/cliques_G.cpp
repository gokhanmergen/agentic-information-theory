// Enumerate maximal cliques of G = C5^{v3} (Z_5^3, x~x' iff some coordinate differs by +-1)
// that contain vertex 0, via Bron-Kerbosch with Tomita pivoting on 128-bit masks.
// Prints the size histogram, and writes all cliques of maximum size (one per line, vertex codes
// 0..124, code = x1 + 5 x2 + 25 x3) to the file given as argv[1] (optional).
#include <cstdio>
#include <cstdint>
#include <vector>
#include <map>
using namespace std;
typedef unsigned __int128 M;
static M adj[125];
static map<int, long long> hist;
static int best = 0;
static vector<vector<int>> bestCl;
static vector<int> R;
static inline int pc(M a) { return __builtin_popcountll((uint64_t)a) + __builtin_popcountll((uint64_t)(a >> 64)); }
static inline int lowbit(M a) { uint64_t lo = (uint64_t)a; if (lo) return __builtin_ctzll(lo); return 64 + __builtin_ctzll((uint64_t)(a >> 64)); }
void bk(M P, M X) {
    if (!P && !X) {
        int s = R.size(); hist[s]++;
        if (s > best) { best = s; bestCl.clear(); }
        if (s == best) bestCl.push_back(R);
        return;
    }
    // pivot maximizing |P cap N(u)|
    M PX = P | X; int bu = -1, bc = -1;
    for (M t = PX; t; t &= t - 1) { int u = lowbit(t); int c = pc(P & adj[u]); if (c > bc) { bc = c; bu = u; } }
    M cand = P & ~adj[bu];
    for (M t = cand; t; t &= t - 1) {
        int v = lowbit(t);
        R.push_back(v);
        bk(P & adj[v], X & adj[v]);
        R.pop_back();
        P &= ~((M)1 << v); X |= ((M)1 << v);
    }
}
int main(int argc, char** argv) {
    for (int a = 0; a < 125; ++a) { adj[a] = 0;
        for (int b = 0; b < 125; ++b) { if (a == b) continue; int aa = a, bb = b, e = 0;
            for (int i = 0; i < 3; ++i) { int d = ((aa % 5) - (bb % 5) + 5) % 5; if (d == 1 || d == 4) e = 1; aa /= 5; bb /= 5; }
            if (e) adj[a] |= (M)1 << b; } }
    R.push_back(0);
    bk(adj[0], 0);
    long long tot = 0;
    for (auto& kv : hist) { printf("size %d: %lld maximal cliques containing 0\n", kv.first, kv.second); tot += kv.second; }
    printf("total %lld; max size %d (%zu cliques)\n", tot, best, bestCl.size());
    if (argc > 1) { FILE* f = fopen(argv[1], "w");
        for (auto& c : bestCl) { for (int v : c) fprintf(f, "%d ", v); fprintf(f, "\n"); } fclose(f); }
}
