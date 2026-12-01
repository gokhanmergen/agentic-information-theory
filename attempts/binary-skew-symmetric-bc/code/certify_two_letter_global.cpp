// Rigorous, libm-free, outward-rounded IEEE-754 interval-arithmetic prover for
// EXACT two-letter Marton tensorization on the BSSC:
//     B_{T \otimes T}(1/2, 0) <= 2 * B_T(1/2, 0)
//     ==>  R_{M,sum}^{(2)}(W_BSSC) = R_{M,sum}^{(1)}(W_BSSC).
//
// Compile STRICTLY WITHOUT fast-math or FMA contraction:
//   clang++ -O3 -fno-fast-math -ffp-contract=off -std=c++17 -pthread \
//       certify_two_letter_global.cpp -o certify_two_letter_global
//
// Modes:
//   ./certify_two_letter_global selftest   (verify Iv arithmetic & print test points for mpmath.iv)
//   ./certify_two_letter_global barrier    (Link 4: certify D_{d0} < 0 on B1, B2, B3 for all 14 cols)
//   ./certify_two_letter_global prove [nthreads]   (Links 4+5: prove ALL 179 canonical problems!)
//   ./certify_two_letter_global negctl     (negative controls: must ABORT, never PROVE)

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cassert>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
#include <chrono>
#include <thread>
#include <mutex>
#include <atomic>

using namespace std;

// ---------------------------------------------------------------------------
// 1. Self-contained, compiler-independent outward-rounded IEEE-754 intervals
// ---------------------------------------------------------------------------
// Under strict IEEE-754 round-to-nearest-even (-fno-fast-math -ffp-contract=off),
// every basic op r = fl(a op b) satisfies |r - exact| <= 0.5 * 2^-52 * |r| + 2^-1074.
// Widening by 1e-15 * |r| + 1e-300 (>= 4.5 ulp + 10^23 * DBL_TRUE_MIN) is provably
// outward-rounded for all |r| < 1e290 without relying on FENV_ACCESS / fesetround.
static constexpr double U_WID = 1e-15;
static constexpr double ETA_WID = 1e-300;

inline double rd_up(double x) {
    double a = (x >= 0.0) ? x : -x;
    return x + (a * U_WID + ETA_WID);
}
inline double rd_dn(double x) {
    double a = (x >= 0.0) ? x : -x;
    return x - (a * U_WID + ETA_WID);
}

struct Iv {
    double lo, hi;
    constexpr Iv() : lo(0.0), hi(0.0) {}
    constexpr Iv(double x) : lo(x), hi(x) {}
    constexpr Iv(double a, double b) : lo(a), hi(b) {}
};

inline Iv operator+(const Iv& a, const Iv& b) {
    return Iv(rd_dn(a.lo + b.lo), rd_up(a.hi + b.hi));
}
inline Iv operator-(const Iv& a, const Iv& b) {
    return Iv(rd_dn(a.lo - b.hi), rd_up(a.hi - b.lo));
}
inline Iv operator-(const Iv& a) {
    return Iv(-a.hi, -a.lo);
}
inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double mn = min(min(p1, p2), min(p3, p4));
    double mx = max(max(p1, p2), max(p3, p4));
    return Iv(rd_dn(mn), rd_up(mx));
}
inline Iv operator/(const Iv& a, const Iv& b) {
    assert(b.lo > 0.0 || b.hi < 0.0);
    double p1 = a.lo / b.lo, p2 = a.lo / b.hi, p3 = a.hi / b.lo, p4 = a.hi / b.hi;
    double mn = min(min(p1, p2), min(p3, p4));
    double mx = max(max(p1, p2), max(p3, p4));
    return Iv(rd_dn(mn), rd_up(mx));
}

// Certified constants from mpmath.iv (120-bit):
//   1/ln(2)       in [1.4426950408889633, 1.4426950408889636]
//   2/ln(2)       in [2.8853900817779265, 2.8853900817779272]
//   1/e           in [0.3678794411714422, 0.3678794411714424]
//   -1/(e*ln(2))  in [-0.5307378454230435, -0.5307378454230431]
//   2*B_1(1/2,0)  >= -0.8992704800743565 (hex -0x1.cc6d2e2c5aebep-1, certified by certify_two_letter_local.py)
static constexpr Iv INV_LN2(1.4426950408889632, 1.4426950408889637);
static constexpr Iv TWO_OVER_LN2(2.8853900817779265, 2.8853900817779272);
static constexpr double INV_E_LO = 0.3678794411714422;
static constexpr double INV_E_HI = 0.3678794411714425;
static constexpr double MIN_XLOG2_LO = -0.5307378454230436;
static constexpr double TARGET_2B1_LO = -0x1.cc6d2e2c5aebep-1; // strict lower bound on 2*B_1(1/2,0)

// Precomputed intervals for 1/(2k+1), k = 0..9
static Iv INV_ODD[10];
void init_constants() {
    for (int k = 0; k < 10; ++k) INV_ODD[k] = Iv(1.0) / Iv(double(2 * k + 1));
}

// Self-contained, LIBM-FREE interval enclosure of log2(s) for exact double s > 0.
// Uses exact IEEE-754 frexp reduction s = m * 2^e with m in [1/sqrt(2), sqrt(2)],
// then z = (m - 1)/(m + 1) satisfies |z| <= 3 - 2*sqrt(2) < 0.171573,
// and log2(m) = (2/ln2) * sum_{k=0}^9 z^(2k+1)/(2k+1) + R_10, |R_10| < 1.2e-17 < 2e-17.
inline Iv iv_log2_pt(double s) {
    assert(s > 0.0 && isfinite(s));
    int e = 0;
    double m = frexp(s, &e); // exact: s == ldexp(m, e), m in [0.5, 1.0)
    if (m < 0.7071067811865476) {
        m *= 2.0; // exact in IEEE-754
        e -= 1;
    }
    Iv M(m);
    Iv z = (M - Iv(1.0)) / (M + Iv(1.0));
    Iv z2 = z * z;
    // Horner evaluation of sum_{k=0}^9 z^(2k) / (2k+1)
    Iv p = INV_ODD[9];
    for (int k = 8; k >= 0; --k) p = INV_ODD[k] + z2 * p;
    Iv log2_m = TWO_OVER_LN2 * (z * p) + Iv(-2e-17, 2e-17);
    return log2_m + Iv(double(e));
}

inline Iv iv_log2(const Iv& x) {
    assert(x.lo > 0.0);
    Iv a = iv_log2_pt(x.lo);
    if (x.lo == x.hi) return a;
    Iv b = iv_log2_pt(x.hi);
    return Iv(a.lo, b.hi);
}

// Rigorous enclosure of {x log2 x : x in [lo, hi]} for 0 <= lo <= hi <= 1
inline Iv iv_xlog2(const Iv& x) {
    double lo = (x.lo > 0.0) ? x.lo : 0.0;
    double hi = (x.hi > 0.0) ? x.hi : 0.0;
    if (hi == 0.0) return Iv(0.0, 0.0);
    Iv f_lo = (lo == 0.0) ? Iv(0.0) : Iv(lo) * iv_log2_pt(lo);
    Iv f_hi = (hi == lo) ? f_lo : Iv(hi) * iv_log2_pt(hi);
    double ymin = min(f_lo.lo, f_hi.lo);
    double ymax = max(f_lo.hi, f_hi.hi);
    if (lo < INV_E_HI && hi > INV_E_LO) ymin = min(ymin, MIN_XLOG2_LO);
    return Iv(ymin, ymax);
}

// ---------------------------------------------------------------------------
// 2. BSSC 2-letter channel (exact dyadics: 0, 1/4, 1/2, 1)
// ---------------------------------------------------------------------------
static double TY2[4][4], TZ2[4][4];
static Iv HZ2_X[4]; // exact: [2, 1, 1, 0]

void init_bssc() {
    init_constants();
    double TY[2][2] = {{1.0, 0.0}, {0.5, 0.5}};
    double TZ[2][2] = {{0.5, 0.5}, {0.0, 1.0}};
    for (int a = 0; a < 2; ++a)
      for (int b = 0; b < 2; ++b)
        for (int c = 0; c < 2; ++c)
          for (int d = 0; d < 2; ++d) {
              TY2[2*a+b][2*c+d] = TY[a][c] * TY[b][d];
              TZ2[2*a+b][2*c+d] = TZ[a][c] * TZ[b][d];
          }
    // H(Z^2 | x) for x = 00, 01, 10, 11 is EXACTLY 2, 1, 1, 0 bits!
    for (int x = 0; x < 4; ++x) {
        Iv s(0.0);
        for (int z = 0; z < 4; ++z) s = s - iv_xlog2(Iv(TZ2[x][z]));
        HZ2_X[x] = s;
    }
}

// Exact dyadic boxes (multiples of 1/256, 100% exact in IEEE-754 double and mpmath.iv!)
struct Box4 { double lo[4], hi[4], d0; };

// Link 3 certified local concavity boxes (from certify_two_letter_local.py):
static constexpr Box4 N_BR = {
    {2.0/256, 24.0/256, 24.0/256, 168.0/256},
    {14.0/256, 44.0/256, 44.0/256, 194.0/256},
    0.0
};
static constexpr Box4 N_22 = {
    {32.0/256, 179.0/256, 5.0/256, 32.0/256},
    {36.0/256, 184.0/256, 8.0/256, 36.0/256},
    0.0
};

// Link 4 certified 3-layer wedding cake of convex barrier cones:
static constexpr Box4 BARRIER_BOXES[3] = {
    {{26.0/256, 168.0/256, 4.0/256, 26.0/256}, {44.0/256, 192.0/256, 12.0/256, 44.0/256}, 3.0/256},
    {{29.0/256, 173.0/256, 4.0/256, 29.0/256}, {40.0/256, 188.0/256, 10.0/256, 40.0/256}, 6.0/256},
    {{31.0/256, 177.0/256, 5.0/256, 31.0/256}, {38.0/256, 186.0/256, 9.0/256, 38.0/256}, 12.0/256},
};

// ---------------------------------------------------------------------------
// 3. Link 4: Rigorous interval certification of D_{d0}(p_tilde, a) < 0
//    Uses 3-variable forward-mode interval AD in (p0, p1, p2) (with p3 = 1-p0-p1-p2)
//    for the Mean Value (centered) form in p, keeping a as an interval (no a=0/1 singularity!).
// ---------------------------------------------------------------------------
struct AD3 {
    Iv v;
    Iv d[3]; // partials wrt p0, p1, p2
    AD3() : v(0.0), d{Iv(0.0), Iv(0.0), Iv(0.0)} {}
    AD3(const Iv& x) : v(x), d{Iv(0.0), Iv(0.0), Iv(0.0)} {}
    AD3(const Iv& x, const Iv& d0, const Iv& d1, const Iv& d2) : v(x), d{d0, d1, d2} {}
};
inline AD3 operator+(const AD3& a, const AD3& b) {
    return AD3(a.v + b.v, a.d[0] + b.d[0], a.d[1] + b.d[1], a.d[2] + b.d[2]);
}
inline AD3 operator-(const AD3& a, const AD3& b) {
    return AD3(a.v - b.v, a.d[0] - b.d[0], a.d[1] - b.d[1], a.d[2] - b.d[2]);
}
inline AD3 operator*(const AD3& a, const AD3& b) {
    return AD3(a.v * b.v,
               a.d[0] * b.v + a.v * b.d[0],
               a.d[1] * b.v + a.v * b.d[1],
               a.d[2] * b.v + a.v * b.d[2]);
}
inline AD3 operator*(const Iv& c, const AD3& a) {
    return AD3(c * a.v, c * a.d[0], c * a.d[1], c * a.d[2]);
}
inline AD3 ad_log2(const AD3& x) {
    Iv lv = iv_log2(x.v);
    Iv deriv = INV_LN2 / x.v;
    return AD3(lv, deriv * x.d[0], deriv * x.d[1], deriv * x.d[2]);
}
inline AD3 ad_xlog2_pos(const AD3& x) {
    // Requires x.v.lo > 0
    Iv lv = iv_log2(x.v);
    Iv deriv = lv + INV_LN2;
    return AD3(iv_xlog2(x.v), deriv * x.d[0], deriv * x.d[1], deriv * x.d[2]);
}

// Compute D_{d0}(p, a) and its gradient wrt (p0, p1, p2) over interval p[4] and interval a
AD3 eval_D_ad3(int c0, int c1, const Iv p_iv[4], const Iv& a, double d0) {
    AD3 p[4] = {
        AD3(p_iv[0], Iv(1.0), Iv(0.0), Iv(0.0)),
        AD3(p_iv[1], Iv(0.0), Iv(1.0), Iv(0.0)),
        AD3(p_iv[2], Iv(0.0), Iv(0.0), Iv(1.0)),
        AD3(p_iv[3], Iv(-1.0), Iv(-1.0), Iv(-1.0))
    };
    Iv one_m_a = Iv(1.0) - a;
    if (one_m_a.lo < 0.0) one_m_a.lo = 0.0;

    // 1) Phi(Q(a)) depends only on a (zero p-derivative!)
    Iv phi_Q = -(iv_xlog2(a) + iv_xlog2(one_m_a));
    for (int z = 0; z < 4; ++z) {
        Iv qz = a * Iv(TZ2[c0][z]) + one_m_a * Iv(TZ2[c1][z]);
        phi_Q = phi_Q + iv_xlog2(qz);
    }
    AD3 total(phi_Q);

    // 2) -Phi(P_t) = sum_j xlog2(p_j) - sum_{v,z} xlog2(pVZ[v,z])
    for (int j = 0; j < 4; ++j) total = total + ad_xlog2_pos(p[j]);
    const int vj0[2] = {0, 1}, vx0[2] = {0, 2}, vj1[2] = {2, 3}, vx1[2] = {1, 3};
    for (int v = 0; v < 2; ++v) {
        for (int z = 0; z < 4; ++z) {
            if (TZ2[vx0[v]][z] == 0.0 && TZ2[vx1[v]][z] == 0.0) continue;
            AD3 pvz = Iv(TZ2[vx0[v]][z]) * p[vj0[v]] + Iv(TZ2[vx1[v]][z]) * p[vj1[v]];
            total = total - ad_xlog2_pos(pvz);
        }
    }

    // 3) grad Psi_c(P_t) . (Q - P_t)
    const int F22[4] = {0, 2, 1, 3};
    for (int o = 0; o < 4; ++o) {
        AD3 pY(Iv(0.0)), pZ(Iv(0.0));
        for (int j = 0; j < 4; ++j) {
            if (TY2[F22[j]][o] > 0.0) pY = pY + Iv(TY2[F22[j]][o]) * p[j];
            if (TZ2[F22[j]][o] > 0.0) pZ = pZ + Iv(TZ2[F22[j]][o]) * p[j];
        }
        AD3 qY(a * Iv(TY2[c0][o]) + one_m_a * Iv(TY2[c1][o]));
        AD3 qZ(a * Iv(TZ2[c0][o]) + one_m_a * Iv(TZ2[c1][o]));
        total = total - Iv(0.5) * ((qY - pY) * ad_log2(pY));
        total = total - Iv(0.5) * ((qZ - pZ) * ad_log2(pZ));
    }

    // 4) Zero-cancellation convexity upper bound on (Psi_k((1-d0)P_t + d0 Q) - Psi_k(P_t)) / d0
    Iv D0(d0), ONE_M_D0(1.0 - d0);
    Iv log2_d0 = iv_log2_pt(d0);
    for (int y = 0; y < 4; ++y) {
        if (TY2[0][y] == 0.0 && TY2[2][y] == 0.0) {
            Iv uq = a * Iv(TY2[c0][y]);
            if (uq.hi > 0.0) total = total + AD3(uq * log2_d0 + iv_xlog2(uq));
        } else {
            AD3 ut = Iv(TY2[0][y]) * p[0] + Iv(TY2[2][y]) * p[1];
            AD3 uq(a * Iv(TY2[c0][y]));
            AD3 ud = ONE_M_D0 * ut + D0 * uq;
            total = total + (uq - ut) * (ad_log2(ud) + AD3(INV_LN2));
        }
        AD3 ut1 = Iv(TY2[1][y]) * p[2] + Iv(TY2[3][y]) * p[3];
        AD3 uq1(one_m_a * Iv(TY2[c1][y]));
        AD3 ud1 = ONE_M_D0 * ut1 + D0 * uq1;
        total = total + (uq1 - ut1) * (ad_log2(ud1) + AD3(INV_LN2));
    }
    return total;
}

// Centered-form enclosure of D_{d0}(p, a) over cell p[0..2] in [lo, hi] intersect Delta_3 and a in [a_lo, a_hi]
Iv eval_D_centered(int c0, int c1, const double lo[4], const double hi[4], double p3l, double p3h, double d0) {
    Iv p_iv[4] = {Iv(lo[0], hi[0]), Iv(lo[1], hi[1]), Iv(lo[2], hi[2]), Iv(p3l, p3h)};
    Iv a(lo[3], hi[3]);
    AD3 full = eval_D_ad3(c0, c1, p_iv, a, d0);
    // Midpoint in (p0, p1, p2) with p3m = 1 - p0m - p1m - p2m (exact if inside box; clamp to [p3l, p3h]?)
    // Note: Mean Value Theorem applies around ANY reference point pm = (p0m, p1m, p2m, 1-p0m-p1m-p2m)
    // provided the line segment from pm to every p in the cell stays inside p_iv!
    // Since pm_k = 0.5*(lo[k]+hi[k]) in [lo[k], hi[k]] for k=0,1,2, we only need pm3 = 1-pm0-pm1-pm2 in [p3l, p3h].
    double pm[3] = {0.5*(lo[0]+hi[0]), 0.5*(lo[1]+hi[1]), 0.5*(lo[2]+hi[2])};
    Iv pm3 = Iv(1.0) - Iv(pm[0]) - Iv(pm[1]) - Iv(pm[2]);
    if (pm3.lo >= p3l && pm3.hi <= p3h) {
        Iv pm_iv[4] = {Iv(pm[0]), Iv(pm[1]), Iv(pm[2]), pm3};
        AD3 at_m = eval_D_ad3(c0, c1, pm_iv, a, d0);
        Iv res = at_m.v;
        for (int k = 0; k < 3; ++k) {
            Iv dx = Iv(lo[k], hi[k]) - Iv(pm[k]);
            res = res + full.d[k] * dx;
        }
        return Iv(max(full.v.lo, res.lo), min(full.v.hi, res.hi));
    }
    return full.v;
}

bool certify_all_barriers() {
    printf("=== LINK 4 (C++ outward-rounded Iv + AD3 centered form): Certifying 3-layer barrier cones ===\n");
    struct Cell { double lo[4], hi[4]; };
    auto t0 = chrono::steady_clock::now();
    for (int bi = 0; bi < 3; ++bi) {
        const Box4& B = BARRIER_BOXES[bi];
        double worst_all = -1e9;
        long long total_cells = 0;
        for (int c0 = 0; c0 < 4; ++c0) {
            for (int c1 = 0; c1 < 4; ++c1) {
                if ((c0 == 0 && c1 == 1) || (c0 == 2 && c1 == 3)) continue;
                vector<Cell> st;
                st.push_back({{B.lo[0], B.lo[1], B.lo[2], 0.0}, {B.hi[0], B.hi[1], B.hi[2], 1.0}});
                long long cells = 0;
                double worst = -1e9;
                while (!st.empty()) {
                    Cell c = st.back(); st.pop_back();
                    Iv p3_lo_iv = Iv(1.0) - Iv(c.hi[0]) - Iv(c.hi[1]) - Iv(c.hi[2]);
                    Iv p3_hi_iv = Iv(1.0) - Iv(c.lo[0]) - Iv(c.lo[1]) - Iv(c.lo[2]);
                    double p3l = max(p3_lo_iv.lo, B.lo[3]);
                    double p3h = min(p3_hi_iv.hi, B.hi[3]);
                    if (p3l > p3h) continue;
                    Iv val = eval_D_centered(c0, c1, c.lo, c.hi, p3l, p3h, B.d0);
                    if (val.hi < 0.0) {
                        ++cells;
                        if (val.hi > worst) worst = val.hi;
                        continue;
                    }
                    if (cells + (long long)st.size() > 5000000LL) {
                        printf("  FAIL barrier B%d col=(%d,%d) val=[%g,%g] cell=[%g..%g,%g..%g,%g..%g,a=%g..%g]\n",
                               bi+1, c0, c1, val.lo, val.hi,
                               c.lo[0], c.hi[0], c.lo[1], c.hi[1], c.lo[2], c.hi[2], c.lo[3], c.hi[3]);
                        return false;
                    }
                    const double sc[4] = {1.0, 1.0, 1.0, 0.25};
                    int bestd = 0; double bestw = -1.0;
                    for (int d = 0; d < 4; ++d) {
                        double w = (c.hi[d] - c.lo[d]) * sc[d];
                        if (w > bestw) { bestw = w; bestd = d; }
                    }
                    double mid = 0.5 * (c.lo[bestd] + c.hi[bestd]);
                    Cell A = c, Bm = c;
                    A.hi[bestd] = rd_up(mid);
                    Bm.lo[bestd] = rd_dn(mid);
                    st.push_back(A); st.push_back(Bm);
                }
                total_cells += cells;
                if (worst > worst_all) worst_all = worst;
            }
        }
        printf("  [CERTIFIED] Barrier B%d (d0=%g): ALL 14 cols max D <= %+.6e (%lld sub-boxes)\n",
               bi + 1, B.d0, worst_all, total_cells);
        fflush(stdout);
    }
    printf("  Link 4 total time: %.3fs\n", chrono::duration<double>(chrono::steady_clock::now() - t0).count());
    fflush(stdout);
    return true;
}

// ---------------------------------------------------------------------------
// 4. Link 5: Rigorous Interval Branch-and-Bound for ALL 179 Canonical Problems
// ---------------------------------------------------------------------------
inline bool vertex_in_box4(const Iv v[4], const Box4& b) {
    for (int k = 0; k < 4; ++k)
        if (v[k].lo < b.lo[k] || v[k].hi > b.hi[k]) return false;
    return true;
}

inline bool vertex_in_box22(const Iv v[4], const int perm[4], const Box4& b) {
    for (int k = 0; k < 4; ++k)
        if (v[perm[k]].lo < b.lo[k] || v[perm[k]].hi > b.hi[k]) return false;
    return true;
}

inline bool vertex_in_cone23(const Iv v[6], const int perm[4], int c0, int c1, const Box4& b) {
    Iv delta = v[c0] + v[c1];
    if (delta.hi > b.d0) return false;
    Iv rem = Iv(1.0) - delta;
    if (rem.lo <= 0.0) return false;
    for (int k = 0; k < 4; ++k) {
        Iv pt = v[perm[k]] / rem;
        if (pt.lo < b.lo[k] || pt.hi > b.hi[k]) return false;
    }
    return true;
}

// Branch V=X (4 vertices in Delta_3)
long long prove_branch_iv(double target_lo, bool use_excl = true, long long cap = 10000000LL) {
    struct Simp4 { Iv v[4][4]; };
    vector<Simp4> st;
    Simp4 root{};
    for (int i = 0; i < 4; ++i)
      for (int j = 0; j < 4; ++j)
        root.v[i][j] = Iv((i == j) ? 1.0 : 0.0);
    st.push_back(root);
    long long proc = 0;

    while (!st.empty()) {
        Simp4 s = st.back(); st.pop_back();
        ++proc;
        if (proc > cap) return -proc;

        if (use_excl) {
            bool all_in = true;
            for (int i = 0; i < 4; ++i) if (!vertex_in_box4(s.v[i], N_BR)) { all_in = false; break; }
            if (all_in) continue;
        }

        // Fixed point x0 in R_{>0}^4 (no exactness requirement on x0!)
        double x0[4] = {0, 0, 0, 0};
        for (int j = 0; j < 4; ++j) {
            double sum = 0.0;
            for (int i = 0; i < 4; ++i) sum += 0.5 * (s.v[i][j].lo + s.v[i][j].hi);
            x0[j] = max(0.25 * sum, 1e-300);
        }
        Iv sum_x0(0.0);
        for (int j = 0; j < 4; ++j) sum_x0 = sum_x0 + Iv(x0[j]);

        Iv pZ0[4];
        Iv log2_pZ0[4];
        for (int z = 0; z < 4; ++z) {
            Iv pz(0.0);
            for (int j = 0; j < 4; ++j) if (TZ2[j][z] > 0.0) pz = pz + Iv(x0[j]) * Iv(TZ2[j][z]);
            pZ0[z] = pz;
            log2_pZ0[z] = iv_log2(pz);
        }

        double ub_max = -1e100;
        for (int i = 0; i < 4; ++i) {
            // KL upper bound on 0.5*H(Z^2)(v_i):
            //   <= 0.5/ln2 * (sum_j x0_j - sum_j v_{i,j}) - 0.5 * sum_z (A_Z v_i)_z log2((A_Z x0)_z)
            Iv sum_v(0.0);
            for (int j = 0; j < 4; ++j) sum_v = sum_v + s.v[i][j];
            Iv val = Iv(0.5) * INV_LN2 * (sum_x0 - sum_v);
            for (int z = 0; z < 4; ++z) {
                Iv pz(0.0);
                for (int j = 0; j < 4; ++j) if (TZ2[j][z] > 0.0) pz = pz + s.v[i][j] * Iv(TZ2[j][z]);
                val = val - Iv(0.5) * pz * log2_pZ0[z];
            }
            // Linear term -sum_j v_{i,j} * H(Z^2|j)
            for (int j = 0; j < 4; ++j) val = val - s.v[i][j] * HZ2_X[j];
            // Convex term -0.5 * H(Y^2)(v_i) = +0.5 * sum_y xlog2((A_Y v_i)_y)
            for (int y = 0; y < 4; ++y) {
                Iv py(0.0);
                for (int j = 0; j < 4; ++j) if (TY2[j][y] > 0.0) py = py + s.v[i][j] * Iv(TY2[j][y]);
                val = val + Iv(0.5) * iv_xlog2(py);
            }
            if (val.hi > ub_max) ub_max = val.hi;
        }
        if (ub_max < target_lo) continue;

        int bi = 0, bj = 1; double bd = -1.0;
        for (int i = 0; i < 4; ++i)
          for (int j = i + 1; j < 4; ++j) {
              double d = 0.0;
              for (int k = 0; k < 4; ++k) {
                  double df = 0.5*(s.v[i][k].lo + s.v[i][k].hi) - 0.5*(s.v[j][k].lo + s.v[j][k].hi);
                  d += df * df;
              }
              if (d > bd) { bd = d; bi = i; bj = j; }
          }
        Simp4 A = s, Bm = s;
        for (int k = 0; k < 4; ++k) {
            Iv mid = Iv(0.5) * (s.v[bi][k] + s.v[bj][k]);
            A.v[bi][k] = mid; Bm.v[bj][k] = mid;
        }
        st.push_back(A); st.push_back(Bm);
    }
    return proc;
}

struct TouchInfo { int perm[4]; int c0, c1; };

vector<TouchInfo> find_touches(int nv, const int* F) {
    vector<TouchInfo> res;
    int targets[2][4] = {{0, 2, 1, 3}, {0, 1, 2, 3}};
    for (int colA = 0; colA < nv; ++colA)
      for (int colB = 0; colB < nv; ++colB) {
          if (colA == colB) continue;
          for (int r0 = 0; r0 < 2; ++r0) {
              int r1 = 1 - r0;
              int p0 = r0*nv + colA, p1 = r0*nv + colB, p2 = r1*nv + colA, p3 = r1*nv + colB;
              for (int t = 0; t < 2; ++t) {
                  if (F[p0]==targets[t][0] && F[p1]==targets[t][1] && F[p2]==targets[t][2] && F[p3]==targets[t][3]) {
                      TouchInfo ti;
                      ti.perm[0]=p0; ti.perm[1]=p1; ti.perm[2]=p2; ti.perm[3]=p3;
                      if (nv == 3) { int colC = 3 - colA - colB; ti.c0 = colC; ti.c1 = 3 + colC; }
                      else { ti.c0 = ti.c1 = -1; }
                      res.push_back(ti);
                  }
              }
          }
      }
    return res;
}

// Singularity-free KL/Gibbs interval upper bound for any (2,2) or (2,3) map!
// c_new(x) = 0.5*H(Y^2)(x) + 0.5*H(Z^2)(x) + H(U|Z^2,V)(x) - H(Z^2|U,V)(x)
// k_new(x) = -H(U, Y^2)(x)
long long prove_map_iv(int nv, const int* F, const vector<TouchInfo>& touches,
                       double target_lo, bool use_excl = true, long long cap = 100000000LL) {
    int n = 2 * nv;
    struct Simp { Iv v[6][6]; };
    vector<Simp> st;
    Simp root{};
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j)
        root.v[i][j] = Iv((i == j) ? 1.0 : 0.0);
    st.push_back(root);
    long long proc = 0;

    while (!st.empty()) {
        Simp s = st.back(); st.pop_back();
        ++proc;
        if (proc > cap) return -proc;

        if (use_excl && !touches.empty()) {
            bool covered = false;
            for (const auto& ti : touches) {
                if (n == 4) {
                    bool ok = true;
                    for (int i = 0; i < 4; ++i) if (!vertex_in_box22(s.v[i], ti.perm, N_22)) { ok = false; break; }
                    if (ok) { covered = true; break; }
                } else {
                    for (int bi = 0; bi < 3; ++bi) {
                        bool ok = true;
                        for (int i = 0; i < 6; ++i)
                            if (!vertex_in_cone23(s.v[i], ti.perm, ti.c0, ti.c1, BARRIER_BOXES[bi])) { ok = false; break; }
                        if (ok) { covered = true; break; }
                    }
                    if (covered) break;
                }
            }
            if (covered) continue;
        }

        // Choose fixed anchor point x0 >= 0 with x0[j] > 0 iff coordinate j is not identically 0 on S
        double x0[6] = {0, 0, 0, 0, 0, 0};
        bool zero_coord[6];
        for (int j = 0; j < n; ++j) {
            bool z = true;
            double sum = 0.0;
            for (int i = 0; i < n; ++i) {
                if (s.v[i][j].hi > 0.0) z = false;
                sum += 0.5 * (s.v[i][j].lo + s.v[i][j].hi);
            }
            zero_coord[j] = z;
            x0[j] = z ? 0.0 : max(sum / n, 1e-300);
        }
        Iv sum_x0(0.0);
        for (int j = 0; j < n; ++j) sum_x0 = sum_x0 + Iv(x0[j]);

        // Marginals at x0 for Y^2 and Z^2
        Iv log2_pY0[4], log2_pZ0[4];
        bool zero_Y[4], zero_Z[4];
        for (int o = 0; o < 4; ++o) {
            Iv py(0.0), pz(0.0);
            for (int j = 0; j < n; ++j) {
                if (!zero_coord[j]) {
                    if (TY2[F[j]][o] > 0.0) py = py + Iv(x0[j]) * Iv(TY2[F[j]][o]);
                    if (TZ2[F[j]][o] > 0.0) pz = pz + Iv(x0[j]) * Iv(TZ2[F[j]][o]);
                }
            }
            zero_Y[o] = (py.hi == 0.0);
            zero_Z[o] = (pz.hi == 0.0);
            if (!zero_Y[o]) log2_pY0[o] = iv_log2(py);
            if (!zero_Z[o]) log2_pZ0[o] = iv_log2(pz);
        }

        // Gibbs upper-bound coefficients for H(U | Z^2, V)(x) - H(Z^2 | U, V)(x):
        // g_uv[idx] = sum_{z: TZ2[fx,z]>0} TZ2[fx,z] * log2( qVZ0[v,z] / (x0[idx] * TZ2[fx,z]) ) - HZ2_X[fx]
        Iv coeff_uv[6];
        for (int v = 0; v < nv; ++v) {
            Iv qVZ0[4];
            for (int z = 0; z < 4; ++z) {
                Iv q(0.0);
                for (int u = 0; u < 2; ++u) {
                    int idx = u * nv + v;
                    if (!zero_coord[idx] && TZ2[F[idx]][z] > 0.0)
                        q = q + Iv(x0[idx]) * Iv(TZ2[F[idx]][z]);
                }
                qVZ0[z] = q;
            }
            for (int u = 0; u < 2; ++u) {
                int idx = u * nv + v;
                if (zero_coord[idx]) {
                    coeff_uv[idx] = Iv(0.0);
                    continue;
                }
                int fx = F[idx];
                Iv g(0.0);
                for (int z = 0; z < 4; ++z) {
                    double tz = TZ2[fx][z];
                    if (tz > 0.0) {
                        Iv ratio = qVZ0[z] / (Iv(x0[idx]) * Iv(tz));
                        g = g + Iv(tz) * iv_log2(ratio);
                    }
                }
                coeff_uv[idx] = g - HZ2_X[fx];
            }
        }

        // Evaluate rigorous interval upper bound at each vertex v_i
        double ub_max = -1e100;
        for (int i = 0; i < n; ++i) {
            Iv sum_v(0.0);
            for (int j = 0; j < n; ++j) sum_v = sum_v + s.v[i][j];
            // 1) KL bound on 0.5*H(Y^2) + 0.5*H(Z^2)
            Iv val = INV_LN2 * (sum_x0 - sum_v);
            for (int o = 0; o < 4; ++o) {
                if (!zero_Y[o]) {
                    Iv py(0.0);
                    for (int j = 0; j < n; ++j)
                        if (!zero_coord[j] && TY2[F[j]][o] > 0.0) py = py + s.v[i][j] * Iv(TY2[F[j]][o]);
                    val = val - Iv(0.5) * py * log2_pY0[o];
                }
                if (!zero_Z[o]) {
                    Iv pz(0.0);
                    for (int j = 0; j < n; ++j)
                        if (!zero_coord[j] && TZ2[F[j]][o] > 0.0) pz = pz + s.v[i][j] * Iv(TZ2[F[j]][o]);
                    val = val - Iv(0.5) * pz * log2_pZ0[o];
                }
            }
            // 2) Gibbs bound on H(U|Z^2,V) - H(Z^2|U,V)
            for (int j = 0; j < n; ++j)
                if (!zero_coord[j]) val = val + s.v[i][j] * coeff_uv[j];
            // 3) Convex term k_new(v_i) = -H(U, Y^2)(v_i) = sum_{u,y} xlog2(pUY)
            for (int u = 0; u < 2; ++u) {
                for (int y = 0; y < 4; ++y) {
                    Iv puy(0.0);
                    for (int v = 0; v < nv; ++v) {
                        int idx = u * nv + v;
                        if (!zero_coord[idx] && TY2[F[idx]][y] > 0.0)
                            puy = puy + s.v[i][idx] * Iv(TY2[F[idx]][y]);
                    }
                    val = val + iv_xlog2(puy);
                }
            }
            if (val.hi > ub_max) ub_max = val.hi;
        }
        if (ub_max < target_lo) continue;

        // Bisect longest edge (using midpoints for branching choice)
        int bi = 0, bj = 1; double bd = -1.0;
        for (int i = 0; i < n; ++i)
          for (int j = i + 1; j < n; ++j) {
              double d = 0.0;
              for (int k = 0; k < n; ++k) {
                  double df = 0.5*(s.v[i][k].lo + s.v[i][k].hi) - 0.5*(s.v[j][k].lo + s.v[j][k].hi);
                  d += df * df;
              }
              if (d > bd) { bd = d; bi = i; bj = j; }
          }
        Simp A = s, Bm = s;
        for (int k = 0; k < n; ++k) {
            Iv mid = Iv(0.5) * (s.v[bi][k] + s.v[bj][k]);
            A.v[bi][k] = mid; Bm.v[bj][k] = mid;
        }
        st.push_back(A); st.push_back(Bm);
    }
    return proc;
}

// ---------------------------------------------------------------------------
// 5. Canonical enumeration of the 20 (2,2) and 158 (2,3) non-degenerate maps
// ---------------------------------------------------------------------------
array<int, 4> canon_22(const array<int, 4>& F) {
    array<int, 4> best = {9, 9, 9, 9};
    const int sw[4] = {0, 2, 1, 3};
    for (int skew = 0; skew < 2; ++skew) {
      for (int swap12 = 0; swap12 < 2; ++swap12) {
        int M[2][2];
        for (int r = 0; r < 2; ++r)
          for (int c = 0; c < 2; ++c) {
              int v = skew ? (3 - F[c*2 + r]) : F[r*2 + c];
              if (swap12) v = sw[v];
              M[r][c] = v;
          }
        for (int rp = 0; rp < 2; ++rp)
          for (int cp = 0; cp < 2; ++cp) {
              int r0 = rp, r1 = 1 - rp, c0 = cp, c1 = 1 - cp;
              array<int, 4> cand = {M[r0][c0], M[r0][c1], M[r1][c0], M[r1][c1]};
              if (cand < best) best = cand;
          }
      }
    }
    return best;
}

array<int, 6> canon_23(const array<int, 6>& F) {
    array<int, 6> best = {9, 9, 9, 9, 9, 9};
    const int sw[4] = {0, 2, 1, 3};
    const int cperms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for (int swap12 = 0; swap12 < 2; ++swap12) {
        int M[2][3];
        for (int r = 0; r < 2; ++r)
          for (int c = 0; c < 3; ++c) {
              int v = F[r*3 + c];
              if (swap12) v = sw[v];
              M[r][c] = v;
          }
        for (int rp = 0; rp < 2; ++rp)
          for (int pi = 0; pi < 6; ++pi) {
              int r0 = rp, r1 = 1 - rp;
              array<int, 6> cand = {
                  M[r0][cperms[pi][0]], M[r0][cperms[pi][1]], M[r0][cperms[pi][2]],
                  M[r1][cperms[pi][0]], M[r1][cperms[pi][1]], M[r1][cperms[pi][2]]
              };
              if (cand < best) best = cand;
          }
    }
    return best;
}

void enumerate_canonical(vector<array<int, 4>>& out22, vector<array<int, 6>>& out23) {
    set<array<int, 4>> s22;
    set<array<int, 6>> s23;
    for (int code = 0; code < 4096; ++code) {
        int v[6];
        for (int k = 0; k < 6; ++k) v[k] = (code >> (2*k)) & 3;
        if (v[0]==v[3] && v[1]==v[4] && v[2]==v[5]) continue; // identical rows
        // unique columns
        vector<pair<int,int>> uc;
        for (int c = 0; c < 3; ++c) {
            pair<int,int> col = {v[c], v[3+c]};
            if (find(uc.begin(), uc.end(), col) == uc.end()) uc.push_back(col);
        }
        if (uc.size() == 1) continue;
        else if (uc.size() == 2) {
            s22.insert(canon_22({uc[0].first, uc[1].first, uc[0].second, uc[1].second}));
        } else {
            s23.insert(canon_23({v[0], v[1], v[2], v[3], v[4], v[5]}));
        }
    }
    out22.assign(s22.begin(), s22.end());
    out23.assign(s23.begin(), s23.end());
    assert(out22.size() == 20 && out23.size() == 158);
}

int main(int argc, char** argv) {
    init_bssc();
    string mode = (argc > 1) ? argv[1] : "prove";

    if (mode == "selftest") {
        // Test iv_log2_pt accuracy and enclosure width on wide range
        double tests[] = {1e-300, 1e-100, 1e-10, 0.001, 0.1584349744680134, 0.25, 0.5, 0.7071067811865475, 1.0, 2.0, 3.0};
        for (double x : tests) {
            Iv L = iv_log2_pt(x);
            double ref = log2(x);
            printf("log2(%.16g): [%.17g, %.17g] width=%.2e contains_libm=%d\n",
                   x, L.lo, L.hi, L.hi - L.lo, (L.lo <= ref && ref <= L.hi));
            assert(L.lo <= ref && ref <= L.hi);
        }
        printf("SELFTEST PASS!\n");
        return 0;
    }

    if (mode == "barrier") {
        return certify_all_barriers() ? 0 : 1;
    }

    if (mode == "negctl") {
        printf("=== NEGATIVE CONTROLS (must ABORT, never PROVE) ===\n");
        long long c1 = prove_branch_iv(TARGET_2B1_LO - 1e-4, false, 500000);
        printf("Branch V=X at 2B1-1e-4 (no excl): %s (%lld simplices)\n", c1 < 0 ? "ABORT (OK)" : "BUG: PROVED!", llabs(c1));
        assert(c1 < 0);
        int F22[4] = {0, 2, 1, 3};
        long long c2 = prove_map_iv(2, F22, {}, TARGET_2B1_LO - 1e-4, false, 500000);
        printf("Map (2,2) [[0,2],[1,3]] at 2B1-1e-4 (no excl): %s (%lld simplices)\n", c2 < 0 ? "ABORT (OK)" : "BUG: PROVED!", llabs(c2));
        assert(c2 < 0);
        int F23[6] = {0, 2, 0, 1, 3, 0};
        long long c3 = prove_map_iv(3, F23, {}, TARGET_2B1_LO - 1e-4, false, 500000);
        printf("Map (2,3) [[0,2,0],[1,3,0]] at 2B1-1e-4 (no excl): %s (%lld simplices)\n", c3 < 0 ? "ABORT (OK)" : "BUG: PROVED!", llabs(c3));
        assert(c3 < 0);
        printf("ALL NEGATIVE CONTROLS PASSED!\n");
        return 0;
    }

    // Mode: prove (Link 4 + Link 5 over ALL 179 canonical problems!)
    int nthreads = (argc > 2) ? atoi(argv[2]) : (int)thread::hardware_concurrency();
    if (nthreads < 1) nthreads = 1;
    printf("Using %d threads. Certified strict lower bound TARGET_2B1_LO = %.17g\n", nthreads, TARGET_2B1_LO);

    if (!certify_all_barriers()) return 1;

    vector<array<int, 4>> m22;
    vector<array<int, 6>> m23;
    enumerate_canonical(m22, m23);

    auto t_start = chrono::steady_clock::now();
    printf("\n=== LINK 5 (C++ outward-rounded Iv): Global BnB over ALL 179 canonical problems ===\n");

    // 1) Branch V=X
    long long c_br = prove_branch_iv(TARGET_2B1_LO, true);
    printf("[1/179] Branch V=X: %s (%lld simplices)\n", c_br >= 0 ? "PROVED" : "ABORT", llabs(c_br));
    assert(c_br >= 0);

    // 2) All 20 (2,2) maps
    long long tot_22 = 0;
    for (int idx = 0; idx < 20; ++idx) {
        auto ts = find_touches(2, m22[idx].data());
        long long c = prove_map_iv(2, m22[idx].data(), ts, TARGET_2B1_LO, true);
        assert(c >= 0);
        tot_22 += c;
    }
    printf("[21/179] All 20 canonical (2,2) maps: ALL PROVED (%lld total simplices)\n", tot_22);

    // 3) All 158 (2,3) maps in parallel!
    atomic<int> next_idx(0);
    atomic<int> done_cnt(0);
    atomic<bool> any_fail(false);
    vector<long long> counts(158, 0);
    vector<int> ntouch(158, 0);
    mutex io_mtx;

    auto worker = [&]() {
        while (true) {
            int i = next_idx.fetch_add(1);
            if (i >= 158) break;
            auto ts = find_touches(3, m23[i].data());
            ntouch[i] = (int)ts.size();
            long long c = prove_map_iv(3, m23[i].data(), ts, TARGET_2B1_LO, true, 100000000LL);
            counts[i] = c;
            if (c < 0) any_fail.store(true);
            int d = done_cnt.fetch_add(1) + 1;
            if (c < 0 || c > 2000000LL || d % 25 == 0 || d == 158) {
                lock_guard<mutex> lk(io_mtx);
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                printf("  [%3d/158] map %d%d%d/%d%d%d (touch=%d): %s (%lld simplices) [%.1fs]\n",
                       d, m23[i][0], m23[i][1], m23[i][2], m23[i][3], m23[i][4], m23[i][5],
                       ntouch[i], c >= 0 ? "PROVED" : "ABORT", llabs(c), el);
                fflush(stdout);
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < nthreads; ++t) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    long long tot_23 = 0, max_23 = 0;
    int max_i = 0;
    for (int i = 0; i < 158; ++i) {
        tot_23 += llabs(counts[i]);
        if (llabs(counts[i]) > max_23) { max_23 = llabs(counts[i]); max_i = i; }
    }
    double total_sec = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    printf("\n======================================================================\n");
    printf("TOTAL SIMPLICES: %lld (branch=%lld, 20x(2,2)=%lld, 158x(2,3)=%lld)\n",
           c_br + tot_22 + tot_23, c_br, tot_22, tot_23);
    printf("Hardest (2,3) map: %d%d%d/%d%d%d (%lld simplices)\n",
           m23[max_i][0], m23[max_i][1], m23[max_i][2], m23[max_i][3], m23[max_i][4], m23[max_i][5], max_23);
    printf("WALL TIME: %.2fs (%d threads)\n", total_sec, nthreads);
    printf("GLOBAL RESULT: %s\n", any_fail.load() ? "FAILED (SOME ABORTED)" : "ALL 179/179 CANONICAL PROBLEMS PROVED AT EXACT ZERO GAP!");
    printf("======================================================================\n");
    return any_fail.load() ? 1 : 0;
}
