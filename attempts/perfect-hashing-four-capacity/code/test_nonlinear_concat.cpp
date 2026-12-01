#include <iostream>
#include <vector>
#include <cmath>
#include <iomanip>
#include <cstdint>
#include <random>
#include <algorithm>

using namespace std;

int mul16(int a, int b) {
    int res = 0;
    for (int i = 0; i < 4; ++i) {
        if (b & 1) res ^= a;
        int hi = a & 8;
        a = (a << 1) & 15;
        if (hi) a ^= 3;
        b >>= 1;
    }
    return res;
}

int main() {
    int M16[16][16];
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            M16[a][b] = mul16(a, b);

    int f4[4] = {0, 1, 6, 7};
    int f16_to_c0[16], f16_to_c1[16];
    for (int i0 = 0; i0 < 4; ++i0)
        for (int i1 = 0; i1 < 4; ++i1) {
            int val = f4[i0] ^ M16[f4[i1]][2];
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

    // Full 4-arg sep52 table (for non-linear permutations): 16^4 = 65536 bytes!
    uint8_t sep52_4[16][16][16][16] = {};
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b)
            for (int c = 0; c < 16; ++c)
                for (int d = 0; d < 16; ++d) {
                    for (int j = 0; j < 5; ++j) {
                        int m = (1 << enc52[a][j]) | (1 << enc52[b][j]) | (1 << enc52[c][j]) | (1 << enc52[d][j]);
                        if (m == 15) { sep52_4[a][b][c][d] = 1; break; }
                    }
                }

    cout << fixed << setprecision(10);
    double p0 = 1650.0 / 4096.0;
    double XY = -log2(1.0 - p0) / 15.0;
    cout << "XY rate = " << XY << ", p0 = " << p0 << "\n";
    for (int N : {3, 4, 5, 6, 8, 10, 12, 17}) {
        cout << "  Independent N=" << setw(2) << N << ": 1-(1-p0)^N = " << (1.0 - pow(1.0 - p0, N)) << "\n";
    }
    cout << "\n";

    // Build [17, 2]_16 codewords
    vector<pair<int,int>> cols;
    cols.push_back({1, 0});
    cols.push_back({0, 1});
    for (int a = 1; a < 16; ++a) cols.push_back({1, a});

    uint8_t base_code[256][17];
    for (int w = 0; w < 256; ++w) {
        int u = w >> 4, v = w & 15;
        for (int c = 0; c < 17; ++c)
            base_code[w][c] = M16[cols[c].first][u] ^ M16[cols[c].second][v];
    }

    // Test 1: Random permutations pi_c on each block of [17, 2]_16!
    mt19937_64 rng(42);
    uint8_t code[256][17];
    for (int trial = 0; trial < 5; ++trial) {
        int perms[17][16];
        for (int c = 0; c < 17; ++c) {
            for (int v = 0; v < 16; ++v) perms[c][v] = v;
            if (trial == 0) {
                // AES inverse map t -> t^14 on cols >= 2!
                if (c >= 2) {
                    for (int v = 1; v < 16; ++v) {
                        int p = 1;
                        for (int k = 0; k < 14; ++k) p = M16[p][v];
                        perms[c][v] = p;
                    }
                }
            } else {
                shuffle(perms[c], perms[c] + 16, rng);
            }
            for (int w = 0; w < 256; ++w) code[w][c] = perms[c][base_code[w][c]];
        }

        // Monte Carlo with 10,000,000 random 4-tuples (w0, w1, w2, w3) in {0..255}^4!
        const int64_t NSAMP = 10000000;
        int64_t first_sep[18] = {};
        for (int64_t s = 0; s < NSAMP; ++s) {
            uint64_t r = rng();
            int w0 = r & 255, w1 = (r >> 8) & 255, w2 = (r >> 16) & 255, w3 = (r >> 24) & 255;
            int k = 17;
            for (int c = 0; c < 17; ++c) {
                if (sep52_4[code[w0][c]][code[w1][c]][code[w2][c]][code[w3][c]]) {
                    k = c; break;
                }
            }
            first_sep[k]++;
        }
        cout << "Trial " << trial << (trial == 0 ? " (AES inverse t^14)" : " (random perms)") << ":\n";
        int64_t cum = 0;
        for (int N = 1; N <= 17; ++N) {
            cum += first_sep[N - 1];
            double p = (double)cum / NSAMP;
            double rate = -log2(1.0 - p) / (15.0 * N);
            if (N <= 8 || N == 12 || N == 17 || rate > XY) {
                string flag = (rate > XY + 1e-4) ? "  <--- BEATS XY!! (VERIFY EXACTLY!!)" : "";
                cout << "  N=" << setw(2) << N << ": p_est=" << setprecision(7) << p
                     << " rate_est=" << setprecision(8) << rate << flag << "\n";
            }
        }
    }
    return 0;
}
