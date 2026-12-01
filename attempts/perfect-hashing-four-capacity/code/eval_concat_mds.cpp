#include <iostream>
#include <vector>
#include <cmath>
#include <iomanip>
#include <cstdint>
#include <algorithm>

using namespace std;

// Exact evaluation of [N, 2]_16 MDS concatenated with [5, 2]_4 MDS!
// Total Q = 256 codewords in {0,1,2,3}^{5*N}.
// Since the concatenated code is F_2-linear (hence translation invariant),
// p_sep = (1 / 256^3) * #{(x, y, z) in F_16^2 x F_16^2 x F_16^2 : separated in at least one block}.

int mul16(int a, int b) {
    int res = 0;
    for (int i = 0; i < 4; ++i) {
        if (b & 1) res ^= a;
        int hi = a & 8;
        a = (a << 1) & 15;
        if (hi) a ^= 3; // x^4 + x + 1
        b >>= 1;
    }
    return res;
}

int main() {
    int M16[16][16];
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            M16[a][b] = mul16(a, b);

    // F_4 = {0, 1, 6, 7} inside F_16
    int f4[4] = {0, 1, 6, 7};
    int f16_to_c0[16], f16_to_c1[16];
    for (int i0 = 0; i0 < 4; ++i0)
        for (int i1 = 0; i1 < 4; ++i1) {
            int val = f4[i0] ^ M16[f4[i1]][2]; // basis {1, alpha=2}
            f16_to_c0[val] = i0;
            f16_to_c1[val] = i1;
        }

    int mul4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    int G52[2][5] = {{1,0,1,1,1},{0,1,1,2,3}};
    int enc52[16][5];
    for (int v = 0; v < 16; ++v) {
        int c0 = f16_to_c0[v], c1 = f16_to_c1[v];
        for (int j = 0; j < 5; ++j)
            enc52[v][j] = mul4[c0][G52[0][j]] ^ mul4[c1][G52[1][j]];
    }

    // sep52[a][b][c] = 1 iff {0, a, b, c} is separated by [5,2]_4
    uint8_t sep52[16][16][16] = {};
    int cnt52 = 0;
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            for (int c = 0; c < 16; ++c) {
                for (int j = 0; j < 5; ++j) {
                    int m = (1 << 0) | (1 << enc52[a][j]) | (1 << enc52[b][j]) | (1 << enc52[c][j]);
                    if (m == 15) { sep52[a][b][c] = 1; cnt52++; break; }
                }
            }
    cout << fixed << setprecision(10);
    double XY = -log2(1.0 - (double)cnt52 / 4096.0) / 15.0;
    cout << "Check [5,2]_4: cnt=" << cnt52 << "/4096, XY rate = " << XY << "\n\n";

    // Build all 17 columns of PG(1, 16):
    // col 0: (1, 0); col 1: (0, 1); col 2..16: (1, a) for a = 1..15!
    // Wait: order the columns in TWO ways:
    //   Order A: F_4-subline first! (1,0), (0,1), (1,1), (1,6), (1,7), then remaining 12!
    //   Order B: standard order (1,0), (0,1), (1,1), (1,2), ..., (1,15)!
    vector<pair<string, vector<pair<int,int>>>> orders;
    {
        vector<pair<int,int>> cols;
        cols.push_back({1, 0});
        cols.push_back({0, 1});
        cols.push_back({1, 1});
        cols.push_back({1, 6});
        cols.push_back({1, 7});
        for (int a = 1; a < 16; ++a)
            if (a != 1 && a != 6 && a != 7) cols.push_back({1, a});
        orders.push_back({"F_4-subline first", cols});
    }
    {
        vector<pair<int,int>> cols;
        cols.push_back({1, 0});
        cols.push_back({0, 1});
        for (int a = 1; a < 16; ++a) cols.push_back({1, a});
        orders.push_back({"Standard PG(1,16)", cols});
    }

    for (auto &[name, cols] : orders) {
        cout << "=== Order: " << name << " ===\n";
        // Precompute code[w][col] for w in 0..255 (u = w>>4, v = w&15)
        uint8_t code[256][17];
        for (int w = 0; w < 256; ++w) {
            int u = w >> 4, v = w & 15;
            for (int c = 0; c < 17; ++c) {
                code[w][c] = M16[cols[c].first][u] ^ M16[cols[c].second][v];
            }
        }
        // Count first column that separates (0, x, y, z) for ALL 256^3 triples!
        // Use bitmask over 17 columns? Even simpler: find minimum col index k in 0..16 that separates!
        int64_t first_sep[18] = {};
        for (int x = 0; x < 256; ++x) {
            for (int y = 0; y < 256; ++y) {
                for (int z = 0; z < 256; ++z) {
                    int k = 17;
                    for (int c = 0; c < 17; ++c) {
                        if (sep52[code[x][c]][code[y][c]][code[z][c]]) {
                            k = c;
                            break;
                        }
                    }
                    first_sep[k]++;
                }
            }
        }
        int64_t cum = 0;
        const double total = 256.0 * 256.0 * 256.0;
        for (int N = 1; N <= 17; ++N) {
            cum += first_sep[N - 1];
            double p_sep = (double)cum / total;
            double rate = -log2(1.0 - p_sep) / (15.0 * N);
            string flag = (rate > XY + 1e-12) ? "  <--- SHATTERS XING-YUAN!!" : "";
            cout << "  N=" << setw(2) << N << " (ell=" << setw(2) << 5*N << "): "
                 << "sep=" << setw(10) << cum << "/16777216"
                 << " p_sep=" << p_sep
                 << " rate=" << rate << flag << "\n";
        }
        cout << "\n";
    }
    return 0;
}
