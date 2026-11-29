#!/usr/bin/env python3
"""Scheme K: a kernel-friendly box bound for the HLL one-letter functional G_T.

Everything here is exact integer arithmetic (Python ints); there is no floating point and no
Arb. The per-box function `box_check` is written so that it can be transcribed line by line
into a Lean `Bool` checker evaluated by `decide +kernel` (see ../../lean/HLL40/BoxCheck.lean).

Objective (nats), for a model with n coordinates p (cells of P_UV, or p_X for a branch):
    G(p) = sum_j w_j h(c_j.p) + sum_k w_k g(d_k.p) + lin.p,   h = -t log t,  g = t log t.
Coefficients c, d and weights w are integers over SC = 10^12 (exact for HLL's decimals).

Box: integers lo <= hi over ONE = 2^D, intersected with {p >= 0, sum p = 1}.

Box bound (all steps are rigorous upper bounds):
  * t-ranges.  For a coefficient vector C >= 0, the exact max of C.p over the box slice is
    min over k of  C_k*ONE + sum_i [(C_i - C_k)^+ hi_i - (C_k - C_i)^+ lo_i]   (LP duality;
    every k gives an upper bound, the min is exact when the slice is nonempty).  Min likewise.
  * Concave h: for every m > 0 and t >= 0,  -t log t <= m - (1 + log m) t <= m - (1 + Lm) t,
    with Lm <= log m.  m is the grid point at or below the midpoint of the t-range.
  * Convex g: for grid points s1 <= t1 <= t2 <= s2 (s1 = 0 allowed) and A >= s1 log s1,
    B >= s2 log s2, convexity gives  t log t <= A + sigma (t - s1)  on [s1, s2] for every
    sigma >= (B - A)/(s2 - s1); sigma is rounded up to the 2^-P grid.
  * The resulting affine function is maximised over the box slice with the same LP formula.
Logarithms enter only through a fixed table: grid points
    m(e, i, j) = (256 + i)(65536 + j) / 2^(24 + e),   0 <= i < 256, 0 <= j <= 256, 0 <= e <= EMAX,
    log m = LA[i] + LB[j] - e log 2,   LA[i] = log(1 + i/256),  LB[j] = log(1 + j/65536),
with each table value enclosed in [lo, hi] / 2^P by the atanh series (verified exactly here;
the Lean side re-verifies the 514 entries once by kernel evaluation).
"""
from __future__ import annotations

import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "independent-cert"))
import model as M  # noqa: E402

SC = 10 ** 12
D = 64
ONE = 1 << D
P = 64
TWO_P = 1 << P
EMAX = 60
NA, NB = 256, 257             # table sizes: i in [0,256), j in [0,256]
DC = SC * SC * TWO_P          # denominator of affine coefficients


def _check(cond, msg):
    if not cond:
        raise RuntimeError("check failed: " + msg)


# ------------------------------------------------------------------ log table (exact)
def log1p_enclosure(x: Fr, K: int):
    """Exact rational enclosure of log(1 + x), x >= 0, via Mathlib's `Real.hasSum_log_one_add`:
    log(1+x) = sum_k 2/(2k+1) y^(2k+1), y = x/(x+2).  Lower = partial sum of K terms (all
    terms >= 0); upper = partial sum + 2 y^(2K+1) / ((2K+1)(1 - y^2)) (geometric tail)."""
    y = x / (x + 2)
    s = Fr(0)
    yp = y
    y2 = y * y
    for k in range(K):
        s += Fr(2, 2 * k + 1) * yp
        yp *= y2
    tail = Fr(2, 2 * K + 1) * yp / (1 - y2)
    return s, s + tail


def _floor(q: Fr) -> int:
    return q.numerator // q.denominator


def _ceil(q: Fr) -> int:
    return -((-q.numerator) // q.denominator)


def build_table(KA=24, KB=6, K2=44):
    LA, LB = [], []
    for i in range(NA):
        lo, hi = log1p_enclosure(Fr(i, 256), KA)
        LA.append((_floor(lo * TWO_P), _ceil(hi * TWO_P)))
    for j in range(NB):
        lo, hi = log1p_enclosure(Fr(j, 65536), KB)
        LB.append((_floor(lo * TWO_P), _ceil(hi * TWO_P)))
    lo, hi = log1p_enclosure(Fr(1), K2)
    LN2 = (_floor(lo * TWO_P), _ceil(hi * TWO_P))
    for a, b in LA + LB + [LN2]:
        _check(b - a <= 3, "table enclosure too wide")
    return LA, LB, LN2


LA, LB, LN2 = build_table()


def grid_val(e, i, j):
    """m(e,i,j) as (numerator, exponent): m = num / 2^(24+e)."""
    return (256 + i) * (65536 + j), 24 + e


def log_lo(e, i, j):
    return LA[i][0] + LB[j][0] - e * LN2[1]          # over 2^P


def log_hi(e, i, j):
    return LA[i][1] + LB[j][1] - e * LN2[0]


def grid_floor(num: int, den: int):
    """Grid point m(e,i,j) <= t = num/den with t/m < 1 + 2^-16, for 0 < t <= 1 and e <= EMAX;
    returns None if t < 2^-EMAX (or, defensively, if an index falls outside the table).
    Mirrors `gridFloor` in lean/HLL40/Checker.lean step by step (Nat arithmetic)."""
    if num <= 0:
        return None
    e = max(0, (den.bit_length() - 1) - (num.bit_length() - 1))   # Nat.log2 den - Nat.log2 num
    if (num << e) < den:
        e += 1
    if e > EMAX:
        return None
    qi = (num << (e + 8)) // den
    if qi < 256 or qi >= 512:
        return None
    qj = (num << (e + 24)) // (qi * den)
    if qj < 65536 or qj > 65536 + 255:
        return None
    return e, qi - 256, qj - 65536


def grid_ceil(num: int, den: int):
    g = grid_floor(num, den)
    if g is None:
        return None
    e, i, j = g
    mn, ex = grid_val(e, i, j)
    if mn * den == num << ex:
        return g
    return e, i, j + 1


# ------------------------------------------------------------------ compiled model
QA = 24 + EMAX                 # constants are integers over SC * 2^(P+QA)
DK = SC << (P + QA)


def log_upper_at(num: int, den: int):
    """For t = num/den >= 2^-EMAX: returns (s-grid point, X) with
    log t <= log_hi(s)/2^P + (t/s - 1); used for g(t) = t log t upper bounds at exact t."""
    return grid_floor(num, den)


def xlogx_upper_N(num: int, den: int) -> int:
    """Integer AN with AN / 2^(P+QA) >= t log t, t = num/den in (0,1].  If t < 2^-EMAX the bound
    t log t <= 0 is used (AN = 0).  Otherwise, with s = m(e,i,j) the grid point <= t,
    t log t <= t (log_hi(s)/2^P + (t - s)/s)."""
    g = grid_floor(num, den)
    if g is None:
        # t log t <= 0 for t <= 1;  t log t <= t (t - 1) in general (never used in practice)
        return 0 if num <= den else -((-(num * (num - den) << (P + QA))) // (den * den))
    e, i, j = g
    mn, ex = grid_val(e, i, j)                 # s = mn / 2^ex
    # t*log_hi/2^P + t*(t - s)/s  =  [num*Lhi*den*mn + 2^P * num*(num*2^ex - mn*den)] / (2^P den^2 mn)
    Lh = log_hi(e, i, j)
    top = num * Lh * den * mn + (num * ((num << ex) - mn * den) << P)
    bot = den * den * mn                       # value = top / (2^P * bot)
    # AN = ceil(value * 2^(P+QA)) = ceil(top * 2^QA / bot)
    return -((-(top << QA)) // bot)


class Model:
    def __init__(self, mdl: M.Model, lin_override=None):
        self.name = mdl.name
        self.n = mdl.n

        def comp(terms):
            out = []
            for w, c in terms:
                W = int(w * SC)
                _check(Fr(W, SC) == w, "weight not over 1e12")
                C = tuple(int(ci * SC) for ci in c)
                _check(all(Fr(Ci, SC) == ci for Ci, ci in zip(C, c)), "coef not over 1e12")
                if any(C):
                    order = tuple(sorted(range(len(C)), key=lambda i: (-C[i], i)))
                    out.append((W, C, order))
            return out
        self.h = comp(mdl.h_terms)
        self.g = comp(mdl.g_terms)
        if lin_override is not None:
            self.lin = list(lin_override)                       # integers over DC
        else:
            _check(not mdl.lin_entropy_rows, "branch model needs lin_override")
            self.lin = []
            for li in mdl.lin:
                v = li * DC
                _check(v.denominator == 1, "lin not exact over DC")
                self.lin.append(int(v))


def branch_model(side):
    """Branch models have lin_x = a_x - H(T(.|x)); we use the exact upper bound
    a_x + sum_t t log t <= a_x + sum_t AN(t)/2^(P+QA) rounded up to the DC grid."""
    mdl = M.superposition_model(side)
    lin = []
    for x in range(3):
        v = M.AVEC[x] + sum(Fr(xlogx_upper_N(t.numerator, t.denominator), 1 << (P + QA))
                            for t in mdl.lin_entropy_rows[x])
        lin.append(_ceil(v * DC))
    return Model(mdl, lin_override=lin)


# ------------------------------------------------------------------ the box check
def lp_max(C, lo, hi):
    """min over k of C_k*ONE + sum_i (C_i-C_k)^+ hi_i - (C_k-C_i)^+ lo_i  (integer over ONE*den(C))."""
    best = None
    for ck in C:
        v = ck * ONE
        for ci, l, h in zip(C, lo, hi):
            d = ci - ck
            if d > 0:
                v += d * h
            elif d < 0:
                v += d * l
        if best is None or v < best:
            best = v
    return best


def lp_min(C, lo, hi):
    return -lp_max([-c for c in C], lo, hi)


def break_idx(lo, hi, cap, order):
    """Greedy breakpoint: walk `order` (coordinates by decreasing coefficient), spending the free
    capacity cap = ONE - sum(lo) on hi - lo; return the coordinate where it runs out.  Mirrors
    `breakIdx` in Checker.lean (the last index is returned if capacity is never exhausted)."""
    for n_, k in enumerate(order):
        if n_ == len(order) - 1:
            return k
        w = hi[k] - lo[k]
        if cap <= w:
            return k
        cap -= w
    return 0


def lp_cand(ck, C, lo, hi):
    v = ck * ONE
    for ci, l, h in zip(C, lo, hi):
        d = ci - ck
        if d > 0:
            v += d * h
        elif d < 0:
            v += d * l
    return v


def lp_max_o(C, order, lo, hi, cap):
    """Single LP-dual candidate at the greedy breakpoint (an upper bound for every choice of the
    candidate; equal to the exact LP maximum when the order is right)."""
    return lp_cand(C[break_idx(lo, hi, cap, order)], C, lo, hi)


def lp_min_o(C, order, lo, hi, cap):
    nC = [-c for c in C]
    return -lp_cand(nC[break_idx(lo, hi, cap, order[::-1])], nC, lo, hi)


ABITS = 12                     # anchor coordinates: a_i = lo_i + ((hi_i - lo_i) * u_i) >> ABITS


def anchor_point(lo, hi, u):
    return [l + (((h - l) * ui) >> ABITS) for l, h, ui in zip(lo, hi, u)]


def box_bound(m: Model, lo, hi, u=None):
    """Returns (const, coef): G(p) <= const/DK + coef.p/DC on the box slice.
    u = None: the tangent point of each h-term is the grid point at or below the midpoint of its
    t-range.  u = anchor (integers in [0, 2^ABITS]): the tangent point is the grid point at or
    below t(a) = C.a at the anchor a = anchor_point(lo, hi, u) (falling back to 2^-EMAX).  Any
    tangent point m > 0 is sound; anchors only sharpen the bound."""
    n = m.n
    const = 0
    coef = list(m.lin)
    den_t = SC * ONE                          # t = T/den_t
    cap = ONE - sum(lo)
    a = anchor_point(lo, hi, u) if u is not None else None
    for W, C, order in m.h:
        t2 = lp_max_o(C, order, lo, hi, cap)
        if t2 <= 0:
            continue
        if a is None:
            t1 = lp_min_o(C, order, lo, hi, cap)
            g = grid_floor(t1 + t2, 2 * den_t)
        else:
            g = grid_floor(sum(c * x for c, x in zip(C, a)), den_t)
        if g is None:
            g = (EMAX, 0, 0)
        e, i, j = g
        mn, ex = grid_val(e, i, j)
        Ll = log_lo(e, i, j)
        const += (W * mn) << (P + QA - ex)                   # W*m over SC*2^(P+QA)
        s = -(TWO_P + Ll) * W                                # over 2^P * SC
        for k in range(n):
            if C[k]:
                coef[k] += s * C[k]
    for W, C, order in m.g:
        t2 = lp_max_o(C, order, lo, hi, cap)
        if t2 <= 0:
            continue
        t1 = max(lp_min_o(C, order, lo, hi, cap), 0)         # t >= 0 on the simplex; clamp keeps the chord sound
        AN = xlogx_upper_N(t1, den_t) if t1 > 0 else 0
        BN = xlogx_upper_N(t2, den_t)
        if t1 == t2:
            const += W * AN
            continue
        # sigma = SG/2^P >= (B - A)/(t2 - t1) = (BN - AN) * den_t / (2^(P+QA) (t2 - t1))
        SG = -((-((BN - AN) * den_t)) // ((t2 - t1) << QA))
        # A - sigma*t1 <= KN / 2^(P+QA),  KN = AN - floor(SG * t1 * 2^QA / den_t)
        KN = AN - ((SG * t1 << QA) // den_t)
        const += W * KN
        for k in range(n):
            if C[k]:
                coef[k] += W * SG * C[k]                      # over SC * 2^P * SC = DC
    return const, coef


def box_upper(m: Model, lo, hi, u=None) -> Fr:
    const, coef = box_bound(m, lo, hi, u)
    return Fr(const, DK) + Fr(lp_max(coef, lo, hi), DC * ONE)


def box_check(m: Model, lo, hi, Tn: int, Td: int, u=None) -> bool:
    """True iff the affine majorant is < T = Tn/Td on the box slice (exact integer test)."""
    const, coef = box_bound(m, lo, hi, u)
    L = lp_max(coef, lo, hi)
    return (const * DC * ONE + L * DK) * Td < Tn * DK * DC * ONE


def tighten(lo, hi):
    slo, shi = sum(lo), sum(hi)
    if slo > ONE or shi < ONE:
        return None
    nlo = [max(l, ONE - (shi - h)) for l, h in zip(lo, hi)]
    nhi = [min(h, ONE - (slo - l)) for l, h in zip(lo, hi)]
    if any(a > b for a, b in zip(nlo, nhi)):
        return None
    return nlo, nhi


# ------------------------------------------------------------------ anchors (untrusted search)
def fw_anchor(m: Model, lo, hi, iters=25):
    """Heuristic (floating point, NOT part of any proof): Frank-Wolfe maximisation over the box
    slice of the concave majorant  sum_h W h(C.p) + (chords of the g-terms) + lin.p ; returns the
    maximiser encoded as an anchor u (integers in [0, 2^ABITS]) relative to the box."""
    import math
    n = m.n
    flo = [x / ONE for x in lo]
    fhi = [x / ONE for x in hi]
    den = float(SC)
    cap = ONE - sum(lo)
    coef0 = [x / DC for x in m.lin]
    for W, C, order in m.g:
        t2 = lp_max_o(C, order, lo, hi, cap) / (SC * ONE)
        if t2 <= 0:
            continue
        t1 = max(lp_min_o(C, order, lo, hi, cap), 0) / (SC * ONE)
        A = t1 * math.log(t1) if t1 > 0 else 0.0
        if t2 - t1 <= 1e-300:
            continue
        B = t2 * math.log(t2)
        sl = (B - A) / (t2 - t1)
        for k in range(n):
            coef0[k] += W / den * sl * C[k] / den
    hs = [(W / den, [c / den for c in C]) for W, C, _ in m.h]

    def lp_arg(g):
        order = sorted(range(n), key=lambda i: -g[i])
        p = list(flo)
        c = 1.0 - sum(flo)
        for i in order:
            inc = min(fhi[i] - flo[i], c)
            if inc > 0:
                p[i] += inc
                c -= inc
        return p
    pts = []
    for i in range(n):
        e = [0.0] * n
        e[i] = 1.0
        pts.append(lp_arg(e))
        e[i] = -1.0
        pts.append(lp_arg(e))
    p = [sum(q[i] for q in pts) / len(pts) for i in range(n)]
    for it in range(iters):
        g = list(coef0)
        for w, C in hs:
            t = sum(c * x for c, x in zip(C, p))
            sl = -(1 + math.log(max(t, 1e-300)))
            for k in range(n):
                g[k] += w * sl * C[k]
        s_ = lp_arg(g)
        gam = 2.0 / (it + 3)
        p = [x + gam * (y - x) for x, y in zip(p, s_)]
    u = []
    for x, l, h in zip(p, flo, fhi):
        if h - l <= 0:
            u.append(0)
        else:
            u.append(max(0, min(1 << ABITS, round((x - l) / (h - l) * (1 << ABITS)))))
    return u
