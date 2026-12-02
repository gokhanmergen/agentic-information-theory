#!/usr/bin/env python3
"""Floating-point exploration behind the [heuristic] claims of the attempt (NOT certificates).

Modes (all deterministic; nats):
  marton-base   one-letter Marton sum rate of the base channel T via the dual
                min_alpha max_p [alpha H(Y) + (1-alpha) H(Z) + C[g_alpha]](p), g_alpha from all 81 maps
                X = f(U,V) (U,V binary, P_UV on a 4-simplex grid of step 1/48) and the two one-sided
                branches; compared with C1 = max I(X;Y) and with the UV sum rate of T.
  jopt M SEED   Nelder-Mead over binary (M=2) or ternary (M=3) auxiliary channels J and the weight w of
                the J-bound functional for T~ on a 120-grid (SEED 0 = start at the certified J).
  gk SEED       Nelder-Mead over pairs (G,K) of binary auxiliary channels in the two-auxiliary-receiver
                sum-rate functional F_GK (Lemma B of the BSSC attempt) for T~, 100-grid.
  fixedp        UV and J-bound functionals at HLL's input p* (base channel), for comparison with
                Marton at p*.
  lmin          smallest L = ln N for which HLL's two-letter/one-letter chain (50),(52) with the
                Theorem-2 weights certifies a positive gap (40-digit mpmath, not interval).
  moreCap       range of I(X;Y) - I(X;Z) over the simplex (is T more capable? no).
Usage: python explore.py MODE [args]
"""
from __future__ import annotations

import itertools
import os
import sys

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import design as Dn  # noqa: E402

TY, TZ, LAM, D0, D1, L = Dn.TY, Dn.TZ, Dn.LAM, Dn.D0, Dn.D1, Dn.L
Ifun, grid, Env, shaping = Dn.Ifun, Dn.grid, Dn.Env, Dn.shaping
TJ0 = Dn.TJ
PSTAR = np.array([float(x) for x in Dn.HD.PSTAR])


def env(P, v):
    return Env(P, v)(P)


def marton_base():
    m = 48
    pts = [c for c in itertools.product(range(m + 1), repeat=3) if sum(c) <= m]
    P = np.array([[a, b, c, m - a - b - c] for a, b, c in pts], float) / m
    data = []
    for f in itertools.product(range(3), repeat=4):
        px = np.zeros((len(P), 3))
        for i in range(4):
            px[:, f[i]] += P[:, i]
        PUY = np.stack([P[:, 0:1] * TY[f[0]] + P[:, 1:2] * TY[f[1]], P[:, 2:3] * TY[f[2]] + P[:, 3:4] * TY[f[3]]], 1)
        PVZ = np.stack([P[:, 0:1] * TZ[f[0]] + P[:, 2:3] * TZ[f[2]], P[:, 1:2] * TZ[f[1]] + P[:, 3:4] * TZ[f[3]]], 1)
        H = lambda A: Dn.hh(A).sum(-1)                         # noqa: E731
        pU, pV = PUY.sum(2), PVZ.sum(2)
        HY, HZ = H(PUY.sum(1)), H(PVZ.sum(1))
        IUY = H(pU) + HY - H(PUY.reshape(len(P), -1))
        IVZ = H(pV) + HZ - H(PVZ.reshape(len(P), -1))
        IUV = H(pU) + H(pV) - H(P)
        data.append((px, HY, HZ, IUY + IVZ - IUV))
    q = grid(120)
    HYq, HZq = Dn.hh(q @ TY).sum(1), Dn.hh(q @ TZ).sum(1)
    I1, I2 = Ifun(q, TY), Ifun(q, TZ)
    best = None
    for al in np.linspace(0, 1, 21):
        X = np.vstack([d[0] for d in data] + [q, q])
        V = np.concatenate([-al * d[1] - (1 - al) * d[2] + d[3] for d in data]
                           + [-al * HYq - (1 - al) * HZq + I1, -al * HYq - (1 - al) * HZq + I2])
        E = Env(X, V)
        tot = al * HYq + (1 - al) * HZq + E(q)
        v = tot.max()
        best = v if best is None else min(best, v)
        print("alpha=%.2f  dual value %.9f at p=%s" % (al, v, q[tot.argmax()].round(4)))
    print("one-letter Marton sum rate of T (grid dual, an estimate) ~ %.9f ; C1 = max I(X;Y) ~ %.9f" % (best, I1.max()))
    P3 = grid(300)
    I1, I2 = Ifun(P3, TY), Ifun(P3, TZ)
    S = np.minimum(I2 + env(P3, I1 - I2), I1 + env(P3, I2 - I1))
    print("UV sum rate of T (grid 300) ~ %.12f at %s ; max I(X;Y) on grid %.12f" % (S.max(), P3[S.argmax()], I1.max()))


def jfun(P, I1, I2, sh, TJ, w):
    IJ = Ifun(P, TJ)
    D, Dp = I1 - IJ, I2 - IJ
    F = w * I1 + (1 - w) * I2 + env(P, (1 - w) * D + env(P, -D)) + env(P, w * Dp + env(P, -Dp))
    return (LAM * F + sh).max()


def jopt(m, seed):
    P = grid(120)
    I1, I2, sh = Ifun(P, TY), Ifun(P, TZ), shaping(P)

    def Jfrom(x):
        X = np.array(x[:3 * (m - 1)]).reshape(3, m - 1)
        E = np.exp(np.c_[X, np.zeros(3)])
        return E / E.sum(1, keepdims=True)
    if m == 2:
        x0 = np.r_[np.log(TJ0[:, 0] / TJ0[:, 1]), 0.0]
    else:
        J3 = np.c_[TJ0 * 0.9, np.full(3, 0.1)]
        x0 = np.r_[np.log(J3[:, :2] / J3[:, 2:3]).ravel(), 0.0]
    x0 = x0 + np.random.default_rng(seed).normal(0, 0.05 if seed else 0.0, len(x0))
    val = lambda x: jfun(P, I1, I2, sh, Jfrom(x), 1 / (1 + np.exp(-x[-1])))   # noqa: E731
    print("start", val(x0), flush=True)
    r = minimize(val, x0, method="Nelder-Mead", options={"maxiter": 800, "xatol": 1e-6, "fatol": 1e-10})
    print("M=%d seed=%d  J-bound(grid 120) = %.10f  J=%s  w=%.4f" % (m, seed, r.fun, Jfrom(r.x).round(6).tolist(),
                                                                    1 / (1 + np.exp(-r.x[-1]))))


def gk(seed):
    P = grid(100)
    I1, I2, sh = Ifun(P, TY), Ifun(P, TZ), shaping(P)

    def Jf(x):
        x = np.asarray(x).reshape(3, 1)
        E = np.exp(np.c_[x, np.zeros(3)])
        return E / E.sum(1, keepdims=True)

    def val(x):
        IG, IK = Ifun(P, Jf(x[:3])), Ifun(P, Jf(x[3:6]))
        F = (0.5 * I1 + 0.5 * I2 + env(P, 0.5 * (I1 - IG) + env(P, IG - I1)) + env(P, 0.5 * (I2 - IK) + env(P, IK - I2))
             + 0.5 * env(P, IG - IK) + 0.5 * env(P, IK - IG))
        return (LAM * F + sh).max()
    x0 = np.log(TJ0[:, 0] / TJ0[:, 1])
    x0 = np.r_[x0, x0] + np.random.default_rng(seed).normal(0, 0.1 if seed else 0.002, 6)
    print("start", val(x0), flush=True)
    r = minimize(val, x0, method="Nelder-Mead", options={"maxiter": 1500, "xatol": 1e-6, "fatol": 1e-10})
    print("seed=%d  GK-bound(grid 100) = %.10f  G=%s K=%s" % (seed, r.fun, Jf(r.x[:3]).round(6).tolist(),
                                                              Jf(r.x[3:]).round(6).tolist()))
    print("reference: J-bound at the certified J on the same grid = %.10f" % jfun(P, I1, I2, sh, TJ0, 0.5))


def fixedp():
    P = np.vstack([grid(300), PSTAR])
    I1, I2, IJ = Ifun(P, TY), Ifun(P, TZ), Ifun(P, TJ0)
    D, Dp = I1 - IJ, I2 - IJ
    FJ = 0.5 * I1 + 0.5 * I2 + env(P, 0.5 * D + env(P, -D)) + env(P, 0.5 * Dp + env(P, -Dp))
    S = np.minimum(I2 + env(P, I1 - I2), I1 + env(P, I2 - I1))
    print("base T at p*: UV sum functional %.8f ; J-bound functional (certified J) %.8f" % (S[-1], FJ[-1]))
    print("compare: one-letter Marton at p* <= 0.09165038339 (HLL/independent cert, T12); two-letter/2 >= 0.0916522972")


def lmin():
    from mpmath import mp, mpf, log, findroot
    mp.dps = 40
    g = [mpf('0.0748378170063101472443353827799'), mpf('0.340175905949018448694728415059'),
         mpf('0.365554585015044188854804593685')]          # grad UB(p*), lifted_instance_arb.out
    p = [mpf(x) for x in ('0.704504835923', '0.172563088231', '0.122932075846')]
    f = mpf('0.09165038339235547466531602')                # f_T12(p*)
    Ms = mpf('0.1833045943278075898887487')                # exact two-letter functional at App.-A law
    C = mpf('0.0092647350296779100317')                    # I(U;V|W) of that law

    def h2(x):
        return -x * log(x) - (1 - x) * log(1 - x)

    def gap(L):
        A = [L + log((1 - p[i]) / p[i]) for i in (0, 1)]
        lam = 1 / (1 + sum((g[2] - g[i]) / A[i] for i in (0, 1)))
        d = [lam * (g[2] - g[i]) / A[i] for i in (0, 1)]
        return lam ** 2 * Ms - 2 * lam * f - 2 * sum(d[i] * h2(p[i]) for i in (0, 1)) - (1 - lam ** 2) * C
    for Lv in (1e3, 1e4, 1e5, 1.2e5, 1e6, 2e6 * float(log(2))):
        print("L = %-12.6g  certified-gap lower bound = %s" % (Lv, mp.nstr(gap(mpf(Lv)), 8)))
    r = findroot(gap, mpf(1e5))
    print("zero crossing L_min = %s nats  (N = e^L = 2^%s)" % (mp.nstr(r, 10), mp.nstr(r / log(2), 8)))


def more_capable():
    P = grid(1000)
    d = Ifun(P, TY) - Ifun(P, TZ)
    print("I(X;Y) - I(X;Z) ranges over [%.6f (at %s), %.6f (at %s)]" % (d.min(), P[d.argmin()], d.max(), P[d.argmax()]))


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "marton-base":
        marton_base()
    elif mode == "jopt":
        jopt(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "gk":
        gk(int(sys.argv[2]))
    elif mode == "fixedp":
        fixedp()
    elif mode == "lmin":
        lmin()
    elif mode == "moreCap":
        more_capable()
    else:
        raise SystemExit(__doc__)
