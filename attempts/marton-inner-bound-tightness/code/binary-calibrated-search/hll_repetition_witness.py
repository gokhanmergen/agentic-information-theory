#!/usr/bin/env python3
"""HLL's two-letter DUAL gain is a REPETITION gain (Claim 1 of the attempt file).

Law: (U,V) binary, X1 = X2 = f(U,V) with f = [[0,1],[2,0]] (HLL's one-letter map (19)), i.e. the
two-letter input is supported on the diagonal {00, 11, 22}.  Then
    G_{T(x)T}(P; c (+) c) = G_{T_rep}(P_UV; c, 2a),   T_rep : x -> ((Y1,Y2), (Z1,Z2)) i.i.d. looks.
We (i) optimise P_UV in float, (ii) rationalise it (denominator 10^12), (iii) evaluate G_{T(x)T} at the
exact rational law in mpmath interval arithmetic (iv, 200 bits) with HLL's constants read as exact
decimals, and (iv) compare with 2*(G19 + 1e-12), where B_T <= G19 + 1e-12 nats is the certified
one-letter upper bound of ../independent-cert (results_1e-12.json).  Nats.

usage: <python with mpmath, numpy, scipy> -I hll_repetition_witness.py
"""
import os
import sys
from fractions import Fraction as Fr

import numpy as np
from mpmath import iv, mp
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'independent-cert'))
import model as M  # noqa: E402  (exact HLL constants, cross-checked against ../hll_check.py)

G19_S = "-1.0647134094427738503"          # HLL G(19), as in ../review/search_FT.py
F = [[0, 1], [2, 0]]


def G_float(p, TY, TZ, al, a):
    """p: 4 cells (u,v) = 00,01,10,11; X1 = X2 = F[u][v]."""
    def H(v):
        v = v[v > 0]
        return -(v * np.log(v)).sum()
    TY2 = {x: np.kron(TY[x], TY[x]) for x in range(3)}
    TZ2 = {x: np.kron(TZ[x], TZ[x]) for x in range(3)}
    cells = [(0, 0), (0, 1), (1, 0), (1, 1)]
    PUY = np.zeros((2, 9)); PVZ = np.zeros((2, 9))
    lin = 0.0
    for i, (u, v) in enumerate(cells):
        x = F[u][v]
        PUY[u] += p[i] * TY2[x]
        PVZ[v] += p[i] * TZ2[x]
        lin += p[i] * 2 * a[x]
    pY, pZ = PUY.sum(0), PVZ.sum(0)
    # G = (1-al) H(Y^2) + al H(Z^2) + H(UV) - H(UY^2) - H(VZ^2) + E a   (bU=bV=bUV=1, kY=al)
    return (1 - al) * H(pY) + al * H(pZ) + H(np.asarray(p)) - H(PUY.ravel()) - H(PVZ.ravel()) + lin


def G_interval(p, TY, TZ, al, a):
    def H(vals):
        s = iv.mpf(0)
        for t in vals:
            s += -(t * iv.log(t))
        return s
    cells = [(0, 0), (0, 1), (1, 0), (1, 1)]
    PUY = [[iv.mpf(0)] * 9 for _ in range(2)]
    PVZ = [[iv.mpf(0)] * 9 for _ in range(2)]
    lin = iv.mpf(0)
    for i, (u, v) in enumerate(cells):
        x = F[u][v]
        for y1 in range(3):
            for y2 in range(3):
                PUY[u][3 * y1 + y2] += p[i] * TY[x][y1] * TY[x][y2]
                PVZ[v][3 * y1 + y2] += p[i] * TZ[x][y1] * TZ[x][y2]
        lin += p[i] * 2 * a[x]
    pY = [PUY[0][k] + PUY[1][k] for k in range(9)]
    pZ = [PVZ[0][k] + PVZ[1][k] for k in range(9)]
    return ((1 - al) * H(pY) + al * H(pZ) + H(p) - H(PUY[0] + PUY[1]) - H(PVZ[0] + PVZ[1]) + lin)


def main():
    TYf = np.array([[float(x) for x in r] for r in M.TY])
    TZf = np.array([[float(x) for x in r] for r in M.TZ])
    al, a = float(M.ALPHA), [float(x) for x in M.AVEC]
    G19 = float(G19_S)
    obj = lambda th: -G_float(np.exp(th - th.max()) / np.exp(th - th.max()).sum(), TYf, TZf, al, a)
    best = None
    rng = np.random.default_rng(0)
    for s in range(30):
        r = minimize(obj, rng.normal(0, 2, 4), method='Nelder-Mead',
                     options=dict(xatol=1e-13, fatol=1e-16, maxiter=4000))
        if best is None or r.fun < best.fun:
            best = r
    p = np.exp(best.x - best.x.max()); p /= p.sum()
    print("float optimum P_UV (00,01,10,11) =", np.array2string(p, precision=12))
    print(f"float  G_rep - 2 G19 = {-best.fun - 2 * G19:+.6e} nats")
    num = [int(round(x * 10**12)) for x in p]
    num[3] = 10**12 - sum(num[:3])
    pq = [Fr(n, 10**12) for n in num]
    assert sum(pq) == 1 and min(pq) > 0
    print("rational witness numerators / 10^12:", num)
    iv.prec = 200
    mp.prec = 200
    ivf = lambda q: iv.mpf(q.numerator) / q.denominator
    TYi = [[ivf(x) for x in r] for r in M.TY]
    TZi = [[ivf(x) for x in r] for r in M.TZ]
    Gw = G_interval([ivf(q) for q in pq], TYi, TZi, ivf(M.ALPHA), [ivf(x) for x in M.AVEC])
    ub2 = 2 * (ivf(Fr(G19_S)) + ivf(Fr(1, 10**12)))
    gap = Gw - ub2
    print(f"interval G_{{T(x)T}}(witness) = [{mp.nstr(mp.mpf(Gw.a.a), 22)}, {mp.nstr(mp.mpf(Gw.b.a), 22)}]")
    print(f"interval G - 2(G19 + 1e-12) = [{mp.nstr(mp.mpf(gap.a.a), 12)}, {mp.nstr(mp.mpf(gap.b.a), 12)}]  "
          f"positive: {bool(gap.a > 0)}")


if __name__ == '__main__':
    main()
