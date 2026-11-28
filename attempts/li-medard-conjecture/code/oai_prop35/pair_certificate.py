"""Independent interval certificate for the pair inequality, Lemma 3.4(1) of OpenAI,
"Hellinger contraction with arbitrary Boolean output bias" (24 Sep 2026).

For a parameter row (Table 1) and every 0 <= p0 < p1 <= 1 and every noise delta with
s = sqrt(4 delta (1-delta)) in [s_lo, s_hi], the manuscript reduces the pair inequality
to the strict sign Delta = K (S + Lambda D) - mu W^2 > 0 and normalizes Delta in three
regions (Appendix B.1, eqs. (B.5)-(B.10) of the PDF, labels sc:case1, sc:case2, sc:Y in the
source).  This script evaluates those normalized expressions with rigorous interval
arithmetic (ivlib.py, our own code) on an adaptive bisection of each region:

  Case 1:  p0 = v^2 u^2, p1 = v^2,           (u, v, j) in [0,1] x [0,0.8] x [0, j_max]
  Case 2:  p0 = 1 - v^2, p1 = 1 - v^2 u^2,   same box
  Case 3:  p0 = l^2,     p1 = 1 - u^2,       (l, u, r) in [0,0.6]^2 x [r_min, r_max]

with delta = j(2u + (1-u)j)/(1+u) in Cases 1-2 and delta = r^2 in Case 3.  The delta range
is derived here directly from [s_lo, s_hi] (delta(s) = (1 - sqrt(1-s^2))/2), not from the
manuscript's r0, r1: j_max = sqrt(delta_hi) suffices because delta(u, j) >= j^2.  A Case 1-2
box is discarded only if the monotone map (u, j) -> delta misses [delta_lo, delta_hi] on it.

A box is certified if (Cases 1-2) the expression is > 0, or (Case 3) Y0 > 0 or
(Y1 > 0 and Y2 > 0), where "> 0" is shown either by the natural interval enclosure or by
the mean-value form  F(x) >= F(c) - sum_i sup|dF/dx_i| * radius_i.  Uncertified boxes are
bisected in all three coordinates.  Usage:

  python3 pair_certificate.py CASE ROW [--maxdepth D] [--chunk N]
"""
import argparse
import sys
import time
from fractions import Fraction as Fr

import numpy as np

from ivlib import AD, DD, E_fun, Iv, enclose, selftest, _up
from params import row as get_row


def table(x, kind, P):
    """Divided-difference tuple of M, R or N (manuscript eq. (B.2)) at the tuple x."""
    L, U, V = P["L"], P["U"], P["V"]
    q2 = 1 - x * x
    q = q2.sqrt()
    h = 2 * (q * x)
    a = L + h * (U + V * h)
    e = (1 + h * a).recip()
    if kind == "M":
        return 4 * (L * x + q * ((2 * L * L - 1) - 2 * U * q2 + h * ((2 * L * U) - 2 * V * q2 + (2 * L * V) * h))) * e
    if kind == "R":
        return 4 * (q2 * (q + x * a)) * e
    if kind == "N":
        return 4 * (q * (x + q * a)) * e
    raise ValueError(kind)


def term(m, u, i):
    """P_i of eq. (B.6): second difference of b^{3/2} M(v sqrt b) on (u^2, i^2, 1)."""
    e = E_fun(u, i)
    o = (1 + u).recip()
    return ((1 - o * e) * m["2"] + (i + e) * m["12"] + e * u * (m["012"] - o * m["02"])) / (1 + i)


def expr12(u, v, j, case, P):
    L, alpha, Lam, mu = P["L"], P["alpha"], P["Lam"], P["mu"]
    d = j * (2 * u + (1 - u) * j)
    w = u + (1 - u) * j
    t = (1 - (1 - u) * d).sqrt()
    kind = "M" if case == 1 else "R"
    m = table(DD.ident(v * u, v * w, v, v), kind, P)
    n = table(DD.ident(v * u, v * t, v, v), kind, P)
    if case == 1:
        F = (1 + u * u / (1 + u)) * m["2"] + u * u * u * m["02"] / (1 + u)
        Z = Fr(1, 8) * (term(m, u, w) + term(n, u, t))
        S0 = alpha * (4 * L - v * m["2"]) + (1 - alpha) * u * u * (4 * L - v * u * m["0"])
        return [Z * S0 + (4 * Lam) * d * (1 - u) * (1 - w.sqr()) * v * Z.sqr()
                - mu * v * F.sqr() / ((4 * L) ** 2)]
    F = (m["2"] + u * m["02"]) / (1 + u)
    Z = Fr(1, 8) * ((F - m["12"] - u * m["012"]) / (1 + w)
                    + (u + w) / (u + t) * (F - n["12"] - u * n["012"]) / (1 + t))
    half = Lam / 2
    S1 = (alpha - half) * u * m["0"] + (1 - alpha - half) * m["2"] + half * (w * m["1"] + t * n["1"])
    return [Z * S1 - mu * (u + w) * (v + F / (4 * L)).sqr()]


def expr3(l, u, r, P):
    L, alpha, Lam, mu = P["L"], P["alpha"], P["Lam"], P["mu"]
    one = AD.wrap(1)
    z = 1 - l.sqr() - u.sqr()
    b = r.sqr() * z
    lp = (l.sqr() + b).sqrt(clip=True)  # radicand >= 0 mathematically (b >= 0)
    up = (u.sqr() + b).sqrt(clip=True)
    n = table(DD.ident(l, l, lp, one), "N", P)
    a = table(DD.ident(u, u, up, one), "R", P)
    Pv = n["2"] + E_fun(l, lp) * n["02"]
    Q = a["2"] + u * a["02"]
    Z = (Q + (u + up) * Pv) / (8 * (1 - r.sqr()) * z)
    W2 = (1 - (u * a["0"] - l * l * n["0"]) / (4 * L * z)).sqr()
    half = Lam / 2
    Y0 = Z * ((alpha - half) * u * a["0"] + half * up * a["2"] + (1 - alpha) * l * l * n["0"]
              + half * b * Pv) - mu * (u + up) * W2
    rest = half * (up - u) * Pv
    Y1 = Z * ((alpha / 2) * a["0"] + rest) - mu * W2
    Y2 = Z * (half * Q + rest) - mu * W2
    return [Y0, Y1, Y2]


def delta_iv(s):
    """Interval enclosure of delta(s) = (1 - sqrt(1 - s^2))/2 for a Fraction s."""
    S = Iv.const(s)
    return (Iv.const(1) - (Iv.const(1) - S.sqr()).sqrt()) * Iv.const(Fr(1, 2))


def initial_box(case, P):
    dlo, dhi = delta_iv(P["s_lo"]), delta_iv(P["s_hi"])
    if case in (1, 2):
        vmax = enclose(Fr(4, 5))[1]
        jmax = float(_up(np.sqrt(dhi.hi)))
        return np.array([0.0, 0.0, 0.0]), np.array([1.0, vmax, jmax]), (dlo, dhi)
    lmax = enclose(Fr(3, 5))[1]
    rmin = float(max(np.nextafter(np.sqrt(dlo.lo), -np.inf), 0.0)) if dlo.lo > 0 else 0.0
    rmax = float(_up(np.sqrt(dhi.hi)))
    return np.array([0.0, 0.0, rmin]), np.array([lmax, lmax, rmax]), (dlo, dhi)


def delta_excluded(lo, hi, dlo, dhi):
    """Boxes (u, v, j) on which delta(u, j) = j^2 + 2u j(1-j)/(1+u) misses [dlo, dhi].
    delta is increasing in u and in j for 0 <= j <= 1, so its range on the box is
    [delta(u_lo, j_lo), delta(u_hi, j_hi)]."""
    def dl(u, j):
        U, J = Iv(u, u), Iv(j, j)
        return J.sqr() + Iv.const(2) * U * J * (Iv.const(1) - J) * (Iv.const(1) + U).recip()
    top = dl(hi[0], hi[2]).hi
    bot = dl(lo[0], lo[2]).lo
    return (top < dlo.lo) | (bot > dhi.hi)


def positive(vals_box, vals_ctr, rad):
    """Per component: natural enclosure > 0, or mean-value form > 0."""
    out = []
    for fb, fc in zip(vals_box, vals_ctr):
        ok = fb.v.lo > 0
        if fb.g is not None:
            bound = np.zeros_like(fc.v.lo)
            for gi, ri in zip(fb.g, rad):
                bound = _up(bound + _up(gi.mag() * ri))
            with np.errstate(invalid="ignore"):
                ok = ok | (fc.v.lo > bound)
        out.append(ok)
    return out


def evaluate(case, P, lo, hi):
    """Boolean array: which boxes are certified."""
    n = lo.shape[1]
    zero = Iv(np.float64(0.0), np.float64(0.0))
    onei = Iv(np.float64(1.0), np.float64(1.0))
    seeds = []
    for i in range(3):
        g = tuple(onei if k == i else zero for k in range(3))
        seeds.append(AD(Iv(lo[i], hi[i]), g))
    ctr = (lo + hi) / 2
    ctr = np.minimum(np.maximum(ctr, lo), hi)
    rad = [np.maximum(_up(hi[i] - ctr[i]), _up(ctr[i] - lo[i])) for i in range(3)]
    cs = [AD(Iv(ctr[i], ctr[i]), None) for i in range(3)]
    with np.errstate(all="ignore"):
        if case in (1, 2):
            vb = expr12(*seeds, case, P)
            vc = expr12(*cs, case, P)
        else:
            vb = expr3(*seeds, P)
            vc = expr3(*cs, P)
    pos = positive(vb, vc, rad)
    if case in (1, 2):
        return pos[0]
    return pos[0] | (pos[1] & pos[2])


def run(case, rowi, maxdepth=40, chunk=20000, verbose=True):
    P = get_row(rowi)
    lo0, hi0, (dlo, dhi) = initial_box(case, P)
    stack = [(lo0[:, None].copy(), hi0[:, None].copy(), 0)]
    leaves = excluded = evals = 0
    depth_hist = {}
    t0 = time.time()
    while stack:
        lo, hi, dep = stack.pop()
        if lo.shape[1] > chunk:
            for k in range(0, lo.shape[1], chunk):
                stack.append((lo[:, k:k + chunk], hi[:, k:k + chunk], dep))
            continue
        if case in (1, 2):
            ex = delta_excluded(lo, hi, dlo, dhi)
            excluded += int(ex.sum())
            lo, hi = lo[:, ~ex], hi[:, ~ex]
            if lo.shape[1] == 0:
                continue
        ok = evaluate(case, P, lo, hi)
        evals += lo.shape[1]
        nok = int(ok.sum())
        leaves += nok
        depth_hist[dep] = depth_hist.get(dep, 0) + nok
        bad = ~ok
        if bad.any():
            if dep >= maxdepth:
                i = int(np.argmax(bad))
                return dict(ok=False, case=case, row=rowi, depth=dep,
                            box=(lo[:, i].tolist(), hi[:, i].tolist()), evals=evals)
            blo, bhi = lo[:, bad], hi[:, bad]
            mid = (blo + bhi) / 2
            kids_lo, kids_hi = [], []
            for mask in range(8):
                clo, chi = blo.copy(), bhi.copy()
                for i in range(3):
                    if mask >> i & 1:
                        clo[i] = mid[i]
                    else:
                        chi[i] = mid[i]
                kids_lo.append(clo)
                kids_hi.append(chi)
            stack.append((np.concatenate(kids_lo, axis=1), np.concatenate(kids_hi, axis=1), dep + 1))
    res = dict(ok=True, case=case, row=rowi, certified_leaves=leaves, excluded_leaves=excluded,
               evaluations=evals, max_depth=max(depth_hist) if depth_hist else 0,
               depth_hist=dict(sorted(depth_hist.items())), seconds=round(time.time() - t0, 1),
               delta_range=(float(dlo.lo), float(dhi.hi)),
               box=(lo0.tolist(), hi0.tolist()))
    if verbose:
        print(res, flush=True)
    return res


def concavity_check(rowi, maxdepth=30):
    """Independent check that G is strictly concave on (0, 1) for the row's kernel (L, U, V).
    With y = sqrt(p):      -G''(y^2)   = (3M + 5yM' + y^2 M'') / (4y),
    with y = sqrt(1 - p):   G''(1-y^2) = (yR' + y^2 R'' - R) / (4y^3),
    so it suffices that 3M + 5yM' + y^2M'' > 0 and R - yR' - y^2R'' > 0 for y in [0, 0.8]
    (p in (0, 0.64] and [0.36, 1)).  Derivatives come from the divided-difference tuple at
    the repeated nodes (y, y, y): entry 01 = f'(y), entry 012 = f''(y)/2."""
    P = get_row(rowi)
    one = AD.wrap(1)
    total = 0
    for kind in ("M", "R"):
        stack = [(np.array([0.0]), np.array([enclose(Fr(4, 5))[1]]), 0)]
        while stack:
            lo, hi, dep = stack.pop()
            y = AD(Iv(lo, hi), None)
            with np.errstate(all="ignore"):
                T = table(DD.ident(y, y, y, one), kind, P)
                f, f1, f2 = T["0"], T["01"], 2 * T["012"]
                val = (3 * f + 5 * y * f1 + y * y * f2) if kind == "M" else (f - y * f1 - y * y * f2)
            ok = val.v.lo > 0
            total += int(ok.sum())
            bad = ~ok
            if bad.any():
                if dep >= maxdepth:
                    return dict(ok=False, row=rowi, kind=kind, box=(lo[bad][0], hi[bad][0]))
                blo, bhi = lo[bad], hi[bad]
                mid = (blo + bhi) / 2
                stack.append((np.concatenate([blo, mid]), np.concatenate([mid, bhi]), dep + 1))
    return dict(ok=True, row=rowi, intervals=total)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("case", type=int, choices=(1, 2, 3))
    ap.add_argument("row", type=int, choices=range(7))
    ap.add_argument("--maxdepth", type=int, default=40)
    ap.add_argument("--chunk", type=int, default=20000)
    a = ap.parse_args()
    selftest()
    r = run(a.case, a.row, a.maxdepth, a.chunk)
    if not r["ok"]:
        print("FAIL", r, flush=True)
        sys.exit(1)
    print("PASS", flush=True)
