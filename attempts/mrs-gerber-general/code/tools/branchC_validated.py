#!/usr/bin/env python3
"""Branch C3-C — Validated enclosure for Lemma M (fixed-Q, corner version).

Lemma M: F(theta) = h(r(theta)*s0, theta) is increasing on [0, pi/3],
i.e. F'(theta) > 0 for theta in (0, pi/3), at the corner points
u1=1.4920, ubar=1.55690432, u2=1.5848 with v=1.1514 (s0=0.569769).

Key exact factorisation (derived in the report, verified numerically
against direct F' evaluation to ~1e-12 relative):
  h(r,theta) = entropy (nats) of p_j = (1+2r cos(theta-2pi j/3))/3
  A(r,theta) = sum_j sin_j ln(1+2r cos_j),  B(r,theta) = sum_j cos_j ln(1+2r cos_j)
  h2 = (2r/3) A,  h1 = -(2/3) B
  F'(theta) = (2 s0 r/3) * sin(3 theta) * D(r, x),   x = cos(3 theta)
  D(r,x) = Atilde(rho,x) - (Btilde(rho,x)/Btilde(r,x)) * Atilde(r,x), rho = s0*r
  A(r,theta) = sin(3 theta) * Atilde(r, x),  B(r,theta) = Btilde(r, x)
  K(r,x) = D(r,x) / ((3/2) s0 (1-s0) r^2),   so F' = s0^2 (1-s0) r^3 sin(3th) K
  => sign(F') on (0,pi/3) = sign(K), since s0 in (0,1), r>0, sin3th>0.
  K(0,x) = 1, K ~ 0.96..1.25 at the corner (numerically).

Atilde, Btilde are evaluated as exact power series in r (log series
ln(1+2r cos phi) = sum_n (-1)^(n+1) (2r cos phi)^n / n, valid for 2r<1)
with trig sums a_n = sum_j sin phi_j cos^n phi_j = sum_m alpha[n,m] sin(3m th),
b_n = sum_j cos phi_j cos^n phi_j = sum_m beta[n,m] cos(3m th),
alpha/beta exact rationals (binomial formula), and
Atilde = sum_n (-1)^(n+1) 2^n r^n/n * sum_m alpha[n,m] U_{m-1}(x),
Btilde = sum_n (-1)^(n+1) 2^n r^n/n * sum_m beta[n,m] T_m(x),
U/T Chebyshev polynomials. Tails bounded rigorously (see report).

Enclosure pipeline per corner point u:
  1. s0 enclosed by mpmath.iv bisection on phi(t)=v (nats).
  2. Theta-interval [0,pi/3] split into cells; per cell, r(theta) enclosed
     by mpmath.iv bisection: [a,b] with h(a,Theta)>u>h(b,Theta) verified
     by interval evaluation over the whole cell (straddle), plus
     Btilde>0 over the box (h strictly decreasing in r) => unique root
     r(theta) in [a,b] for every theta in the cell.
  3. K enclosed per cell with float64 interval arithmetic (outward
     rounding via nextafter, 1 ulp per op) over r in [a,b], x in
     cos(3*cell), rho = s0*r, plus rigorous series-tail intervals.
  4. min over cells of the K lower bound; if > 0, Lemma M is [proved]
     (computer-assisted) at that corner point.

All error terms are accounted for: (i) s0 enclosure, (ii) r enclosure
per cell (straddle verified, not assumed), (iii) series truncation tails,
(iv) float64 rounding (outward by >=1 ulp per op), (v) coefficient
rounding (exact Fractions widened by 2 ulp), (vi) x-interval endpoints
(mpmath.iv cos, converted outward).
"""
import json, math, sys
from fractions import Fraction as Fr
from math import comb, nextafter, inf

import numpy as np
from scipy.optimize import brentq

from mpmath import mp, mpf, iv

mp.dps = 80
LN2 = math.log(2.0)

N_SERIES = 60          # series truncation order
DTHETA = 0.01          # theta-cell width (rad)
OUT_DIR = "results/cycle3"
US = [1.4920, 1.55690432, 1.5848]
V = 1.1514

# ---------------------------------------------------------------- exact coeffs
def coeffs(N):
    """alpha[(n,m)], beta[(n,m)] exact rationals."""
    alpha, beta = {}, {}
    for n in range(1, N + 1):
        for k in range(n + 1):
            pre = Fr(3, 2 ** (n + 1)) * comb(n, k)
            for (m, sgn) in ((n - 2 * k + 1, 1), (n - 2 * k - 1, -1)):
                if m != 0 and m % 3 == 0:
                    mm = abs(m) // 3
                    alpha[(n, mm)] = alpha.get((n, mm), Fr(0)) + pre * sgn * (1 if m > 0 else -1)
            for m in (n - 2 * k + 1, n - 2 * k - 1):
                if m % 3 == 0:
                    mm = abs(m) // 3
                    beta[(n, mm)] = beta.get((n, mm), Fr(0)) + pre
    return alpha, beta

ALPHA, BETA = coeffs(N_SERIES)

def check_tail_bounds():
    """Verify (exactly) the per-n bounds used for the tails:
    S_alpha(n) = sum_m |alpha|*m <= (n+1)(n+4)/12,
    S_beta(n)  = sum_m |beta|    <= (n+7)/2."""
    for n in range(1, N_SERIES + 1):
        sa = sum(abs(ALPHA.get((n, m), Fr(0))) * m for m in range(1, (n + 4) // 3 + 2))
        sb = sum(abs(BETA.get((n, m), Fr(0))) for m in range(0, (n + 4) // 3 + 2))
        assert sa <= Fr((n + 1) * (n + 4), 12), (n, sa)
        assert sb <= Fr(n + 7, 2), (n, sb)
    return True

# ------------------------------------------------- float64 interval arithmetic
class I:
    """Closed float64 interval [lo,hi], every op rounded outward >=1 ulp."""
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi, (lo, hi)
        self.lo, self.hi = float(lo), float(hi)
    def __repr__(self):
        return f"[{self.lo:.17g},{self.hi:.17g}]"
    @staticmethod
    def _widen(x, y):
        return (nextafter(x, -inf), nextafter(y, inf))
    def __add__(self, o):
        o = o if isinstance(o, I) else I(o)
        a, b = self.lo + o.lo, self.hi + o.hi
        return I(*I._widen(a, b))
    def __sub__(self, o):
        o = o if isinstance(o, I) else I(o)
        a, b = self.lo - o.hi, self.hi - o.lo
        return I(*I._widen(a, b))
    def __mul__(self, o):
        o = o if isinstance(o, I) else I(o)
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(*I._widen(min(ps), max(ps)))
    def __truediv__(self, o):
        o = o if isinstance(o, I) else I(o)
        assert o.lo > 0 or o.hi < 0, "division by interval containing 0"
        qs = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi]
        return I(*I._widen(min(qs), max(qs)))
    def __neg__(self):
        return I(-self.hi, -self.lo)

def iconst_frac(fr):
    """Exact Fraction -> float interval containing it (widened 2 ulp)."""
    f = float(fr)
    lo = nextafter(nextafter(f, -inf), -inf)
    hi = nextafter(nextafter(f, inf), inf)
    return I(lo, hi)

def iconst_float(x, ulps=2):
    lo = hi = float(x)
    for _ in range(ulps):
        lo = nextafter(lo, -inf)
        hi = nextafter(hi, inf)
    return I(lo, hi)

def ipow_pos(base, n):
    """base^n for base>0 interval, by repeated interval multiplication."""
    assert base.lo > 0
    out = I(1.0)
    for _ in range(n):
        out = out * base
    return out

# precomputed coefficient intervals
ALPHA_I = {k: iconst_frac(v) for k, v in ALPHA.items()}
BETA_I = {k: iconst_frac(v) for k, v in BETA.items()}
MAXM = {}
for n in range(1, N_SERIES + 1):
    MAXM[n] = max([m for (nn, m) in list(ALPHA) + list(BETA) if nn == n] + [0])

def cheb_U(m, x):
    """U_m(x) interval, recurrence. m>=0."""
    if m == 0:
        return I(1.0)
    if m == 1:
        return I(2.0) * x
    u0, u1 = I(1.0), I(2.0) * x
    for _ in range(2, m + 1):
        u0, u1 = u1, I(2.0) * x * u1 - u0
    return u1

def cheb_T(m, x):
    if m == 0:
        return I(1.0)
    if m == 1:
        return x
    t0, t1 = I(1.0), x
    for _ in range(2, m + 1):
        t0, t1 = t1, I(2.0) * x * t1 - t0
    return t1

def tail_A(q):
    """Rigorous upper bound on |Atilde - Atilde_N|, q=2*r_hi<1.
    term_n <= q^n * n/6 for n>=6 (see report); tail = (1/6) sum_{n>N} n q^n
    = (1/6) q^(N+1) ((N+1) - N q)/(1-q)^2, computed with outward rounding."""
    N = N_SERIES
    qq = q
    val = (qq ** (N + 1)) * ((N + 1) - N * qq) / (1 - qq) ** 2 / 6.0
    return nextafter(nextafter(val, inf), inf)

def tail_B(q):
    """Rigorous upper bound on |Btilde - Btilde_N|: term_n <= q^n for n>=7."""
    N = N_SERIES
    val = (q ** (N + 1)) / (1 - q)
    return nextafter(nextafter(val, inf), inf)

def Atilde_I(r, x, q):
    maxm = max(MAXM.values())
    Ulist = [I(1.0)]
    if maxm >= 1:
        Ulist.append(I(2.0) * x)
    for m in range(2, maxm + 1):
        Ulist.append(I(2.0) * x * Ulist[m - 1] - Ulist[m - 2])
    s = I(0.0)
    rpow = I(1.0)
    for n in range(1, N_SERIES + 1):
        rpow = rpow * r
        inner = I(0.0)
        for m in range(1, MAXM[n] + 1):
            c = ALPHA_I.get((n, m))
            if c is not None:
                inner = inner + c * Ulist[m - 1]
        s = s + iconst_frac(Fr((-1) ** (n + 1) * 2 ** n, n)) * rpow * inner
    t = tail_A(q)
    return I(s.lo - t, s.hi + t)

def Btilde_I(r, x, q):
    maxm = max(MAXM.values())
    Tlist = [I(1.0)]
    if maxm >= 1:
        Tlist.append(x)
    for m in range(2, maxm + 1):
        Tlist.append(I(2.0) * x * Tlist[m - 1] - Tlist[m - 2])
    s = I(0.0)
    rpow = I(1.0)
    for n in range(1, N_SERIES + 1):
        rpow = rpow * r
        inner = I(0.0)
        for m in range(0, MAXM[n] + 1):
            c = BETA_I.get((n, m))
            if c is not None:
                inner = inner + c * Tlist[m]
        s = s + iconst_frac(Fr((-1) ** (n + 1) * 2 ** n, n)) * rpow * inner
    t = tail_B(q)
    return I(s.lo - t, s.hi + t)

# ------------------------------------------------------------- mpmath.iv helpers
def h_iv(r_iv, th_iv):
    """Entropy (bits) interval of p_j=(1+2r cos(th-2pi j/3))/3 over iv args."""
    tot = iv.mpf(0)
    for j in range(3):
        cj = iv.cos(th_iv - iv.mpf(2) * iv.pi * j / 3)
        pj = (iv.mpf(1) + iv.mpf(2) * r_iv * cj) / 3
        assert pj.a > 0, f"p_j interval not positive: {pj}"
        tot = tot - pj * (iv.log(pj) / iv.log(2))
    return tot

def phi_iv(t_iv):
    """phi(t) = H(1-2t,t,t) in nats, interval."""
    a = iv.mpf(1) - 2 * t_iv
    return -a * iv.log(a) - 2 * t_iv * iv.log(t_iv)

def bisect_iv(func, lo, hi, target, iters=120):
    """Return (lo,hi) floats with func(lo)<target<func(hi) verified by
    interval evaluation at the endpoints (func monotone increasing)."""
    flo, fhi = float(lo), float(hi)
    for _ in range(iters):
        mid = (flo + fhi) / 2
        fmid = func(iv.mpf(mid))
        if fmid.b < target:
            flo = mid
        elif fmid.a > target:
            fhi = mid
        else:
            break
    # verify straddle at the returned endpoints
    assert func(iv.mpf(flo)).b < target, "lo straddle failed"
    assert func(iv.mpf(fhi)).a > target, "hi straddle failed"
    return flo, fhi

def s0_interval(v_bits):
    """Enclose s0 = 1-3t(v), t solving phi(t)=v (nats). Returns (lo,hi) floats."""
    target = mp.mpf(v_bits) * mp.log(2)
    tlo, thi = bisect_iv(lambda t: phi_iv(t), 1e-9, 1 / 3 - 1e-9, target)
    # s0 = 1-3t : t in [tlo,thi] => s0 in [1-3thi, 1-3tlo]
    return (nextafter(1 - 3 * thi, -inf), nextafter(1 - 3 * tlo, inf)), (tlo, thi)

# ------------------------------------------------------------- float64 helpers
def H_float(p):
    return float(-sum(x * math.log2(x) for x in p if x > 0))

def h_rt_float(r, th):
    return H_float([(1 + 2 * r * math.cos(th - 2 * math.pi * j / 3)) / 3 for j in range(3)])

def r_of_u_float(u, th):
    return brentq(lambda r: h_rt_float(r, th) - u, 1e-12, 1 - 1e-9, xtol=1e-14)

def h_mp(r, th):
    """Entropy (bits) at a point, mpmath dps=80 (error < 1e-70)."""
    tot = mp.mpf(0)
    for j in range(3):
        pj = (1 + 2 * mp.mpf(r) * mp.cos(mp.mpf(th) - 2 * mp.pi * j / 3)) / 3
        tot = tot - pj * (mp.log(pj) / mp.log(2))
    return tot

def crude_box_check():
    """Rigorous bootstrap: Atilde<0 and Btilde>0 over the crude box
    r in [0.001, 0.35], x=cos(3 theta) in [-1,1], via series interval
    evaluation on geometric r-subcells (ratio 1.05). This gives, with no
    circularity (pure function enclosures, no r(theta) involved):
      h1 = -(2/3) Btilde/ln2 < 0  (h strictly decreasing in r),
      h2 = (2r/3) Atilde/ln2 < 0  (h strictly decreasing in theta)
    for every (r,theta) in the crude box. Returns (Atilde range, Btilde range)."""
    x_all = I(-1.0, 1.0)
    r_lo, r_hi = 0.001, 0.35
    cells = []
    r = r_lo
    a_min, b_min = inf, inf
    a_max, b_max = -inf, -inf
    while r < r_hi:
        r2 = min(r * 1.05, r_hi)
        rr = I(r, r2)
        At = Atilde_I(rr, x_all, 2 * r2)
        Bt = Btilde_I(rr, x_all, 2 * r2)
        assert At.hi < 0, f"Atilde not negative on crude subcell [{r},{r2}]: {At}"
        assert Bt.lo > 0, f"Btilde not positive on crude subcell [{r},{r2}]: {Bt}"
        a_min = min(a_min, At.lo); a_max = max(a_max, At.hi)
        b_min = min(b_min, Bt.lo); b_max = max(b_max, Bt.hi)
        cells.append((r, r2))
        r = r2
    return (a_min, a_max), (b_min, b_max), len(cells)

def bisect_point_r(u, th):
    """Rigorous enclosure of r solving h(r,th)=u at a FIXED theta (point
    evaluations, mpmath dps=80, error <1e-70; bisection gap >> that).
    h is strictly decreasing in r (crude-box check), so the root is unique.
    Returns (lo,hi) with h(lo,th)>u>h(hi,th), verified with 1e-60 slack."""
    target = mp.mpf(u)
    lo, hi = mp.mpf("1e-9"), mp.mpf("0.5")  # r_max(theta)>=1/2 for all theta
    assert h_mp(lo, th) > target and h_mp(hi, th) < target
    for _ in range(100):
        mid = (lo + hi) / 2
        if h_mp(mid, th) > target:
            lo = mid
        else:
            hi = mid
    assert h_mp(lo, th) - target > mp.mpf("1e-60")
    assert target - h_mp(hi, th) > mp.mpf("1e-60")
    return float(lo), float(hi)

def cell_r_enclosure(u, th_lo, th_hi, h2max, r_box):
    """Enclose r(theta) for theta in [th_lo,th_hi] by a MEAN-VALUE straddle:
    h(r,theta) = h(r,th_m) +- h2max*(dtheta/2) (h smooth in theta, |h2|<=h2max
    over the box). Check h(a,th_m)-W > u > h(b,th_m)+W with 80-digit point
    evaluations; with h strictly decreasing in r (Btilde>0 over the box,
    checked per-u), the unique root r(theta) lies in [a,b] for all theta
    in the cell. This avoids the dependency blow-up of naive interval
    evaluation of h over a theta-cell (individual -p log p terms vary
    O(r*dtheta) while their sum varies only O(r^3*dtheta))."""
    th_m = 0.5 * (th_lo + th_hi)
    r_m = r_of_u_float(u, th_m)
    W = h2max * (th_hi - th_lo) / 2 + mp.mpf("1e-60")
    target = mp.mpf(u)
    def straddles(a, b):
        if a <= 0 or b <= 0:
            return False
        assert a >= r_box[0] and b <= r_box[1], "trial [a,b] left the r-box"
        return h_mp(a, th_m) - W > target and h_mp(b, th_m) + W < target
    eps = 1e-6
    while not straddles(r_m - eps, r_m + eps):
        eps *= 2
        assert eps < 0.2, "epsilon blew up"
        assert r_m - eps >= r_box[0], "epsilon hit the r-box edge"
    lo_e, hi_e = eps / 2, eps
    for _ in range(30):
        mid = 0.5 * (lo_e + hi_e)
        if straddles(r_m - mid, r_m + mid):
            hi_e = mid
        else:
            lo_e = mid
    return r_m - hi_e, r_m + hi_e, r_m, hi_e

# ------------------------------------------------------------- main enclosure
def enclose_K(u, s0_iv):
    s0_lo, s0_hi = s0_iv
    s0 = I(s0_lo, s0_hi)
    one_minus_s0 = I(1.0) - s0
    # --- rigorous r-box: crude box [0.001,0.35] contains r(theta) because
    # h(0.35,0)<u (theta=0 is the max of h(0.35,.) by theta-monotonicity)
    # and h(0.001,pi/3)>u (theta=pi/3 is the min); then r(theta) is
    # monotone decreasing in theta, so r(theta) in [r(pi/3), r(0)],
    # enclosed by rigorous point bisection; widen the box by 5% so the
    # per-cell trial intervals [a,b] stay inside it. ---
    assert h_mp(0.35, 0.0) < mp.mpf(u) - mp.mpf("1e-9"), "crude upper r bound fails"
    assert h_mp(0.001, math.pi / 3) > mp.mpf(u) + mp.mpf("1e-9"), "crude lower r bound fails"
    r60_lo, r60_hi = bisect_point_r(u, math.pi / 3)
    r0_lo, r0_hi = bisect_point_r(u, 0.0)
    span = r0_hi - r60_lo
    r_box = I(r60_lo - 0.05 * span, r0_hi + 0.05 * span)
    x_all = I(-1.0, 1.0)
    q_box = 2 * r_box.hi
    assert q_box < 1
    At_box = Atilde_I(r_box, x_all, q_box)
    Bt_box = Btilde_I(r_box, x_all, q_box)
    assert At_box.hi < 0, f"Atilde not negative over box: {At_box}"
    assert Bt_box.lo > 0, f"Btilde not positive over box: {Bt_box}"
    # |h2| (bits/rad) <= (2 r_hi/(3 ln2)) * max|Atilde| ; h2=(2r/3)A/ln2
    h2max = (2 * r_box.hi / (3 * LN2)) * (-At_box.lo)
    cells = []
    ncell = int(math.ceil((math.pi / 3) / DTHETA))
    min_K_lo = inf
    min_B_lo = inf
    worst = None
    for i in range(ncell):
        th_lo = i * DTHETA
        th_hi = min((i + 1) * DTHETA, math.pi / 3)
        a, b, r_m, eps = cell_r_enclosure(u, th_lo, th_hi, h2max, (r_box.lo, r_box.hi))
        assert a >= r_box.lo and b <= r_box.hi, "cell r-interval left the box"
        r = I(nextafter(a, -inf), nextafter(b, inf))
        # x = cos(3 theta) over the cell: cos decreasing on [0,pi]
        x_iv = iv.cos(iv.mpf([mpf(3 * th_lo), mpf(3 * th_hi)]))
        x = I(float(x_iv.a), float(x_iv.b))
        x = I(nextafter(x.lo, -inf), nextafter(x.hi, inf))
        rho = I(s0_lo, s0_hi) * r
        q = 2 * r.hi
        assert q < 1
        At_r = Atilde_I(r, x, q)
        At_rho = Atilde_I(rho, x, 2 * rho.hi)
        Bt_r = Btilde_I(r, x, q)
        Bt_rho = Btilde_I(rho, x, 2 * rho.hi)
        assert Bt_r.lo > 0 and Bt_rho.lo > 0, f"Btilde not positive: {Bt_r} {Bt_rho}"
        D = At_rho - (Bt_rho / Bt_r) * At_r
        denom = I(1.5) * s0 * one_minus_s0 * (r * r)
        K = D / denom
        min_B_lo = min(min_B_lo, Bt_r.lo, Bt_rho.lo)
        if K.lo < min_K_lo:
            min_K_lo = K.lo
            worst = (th_lo, th_hi, a, b, K.lo, K.hi)
        cells.append(dict(th_lo=th_lo, th_hi=th_hi, r_lo=a, r_hi=b,
                          K_lo=K.lo, K_hi=K.hi, B_lo=min(Bt_r.lo, Bt_rho.lo)))
    return dict(u=u, s0=[s0_lo, s0_hi], n_cells=len(cells),
                r_box=[r_box.lo, r_box.hi],
                r_endpoints={"r_pi_over_3": [r60_lo, r60_hi], "r_0": [r0_lo, r0_hi]},
                Atilde_box=[At_box.lo, At_box.hi],
                Btilde_box=[Bt_box.lo, Bt_box.hi], h2max_bits_per_rad=h2max,
                min_K_lo=min_K_lo, min_B_lo=min_B_lo, worst=worst, cells=cells)

def main():
    assert check_tail_bounds()
    (a_rng, b_rng, ncrude) = crude_box_check()
    print(f"crude box [0.001,0.35] x [-1,1]: Atilde in [{a_rng[0]:.6f},{a_rng[1]:.6f}] (<0), "
          f"Btilde in [{b_rng[0]:.6f},{b_rng[1]:.6f}] (>0) over {ncrude} subcells")
    (s0_lo, s0_hi), (tlo, thi) = s0_interval(V)
    print(f"s0 in [{s0_lo:.15f}, {s0_hi:.15f}]  (t(v) in [{tlo:.12f},{thi:.12f}])")
    out = {"v": V, "s0": [s0_lo, s0_hi], "N_series": N_SERIES, "dtheta": DTHETA,
           "points": []}
    for u in US:
        res = enclose_K(u, (s0_lo, s0_hi))
        print(f"u={u}: r_box=[{res['r_box'][0]:.6f},{res['r_box'][1]:.6f}] "
              f"Atilde_box=[{res['Atilde_box'][0]:.6f},{res['Atilde_box'][1]:.6f}] "
              f"Btilde_box_lo={res['Btilde_box'][0]:.6f} h2max={res['h2max_bits_per_rad']:.3e} "
              f"cells={res['n_cells']} min K_lo={res['min_K_lo']:.6f} "
              f"worst cell th=[{res['worst'][0]:.3f},{res['worst'][1]:.3f}] "
              f"r=[{res['worst'][2]:.6f},{res['worst'][3]:.6f}] K in [{res['worst'][4]:.6f},{res['worst'][5]:.6f}]")
        out["points"].append(res)
    import os
    os.makedirs(OUT_DIR, exist_ok=True)
    with open(f"{OUT_DIR}/branchC_enclosure.json", "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", f"{OUT_DIR}/branchC_enclosure.json")

if __name__ == "__main__":
    main()
