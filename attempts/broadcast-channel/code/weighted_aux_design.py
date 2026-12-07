#!/usr/bin/env python3
"""Design script (untrusted) for weighted auxiliary-receiver outer bounds.

Computes high-precision rational parameter proposals for:
  (A) Weighted UV and weighted 1-aux bound F_J^{(mu, gamma)} on BSSC
      for mu in {1.01, 1.02, 1.05, 1.10, 1.20, 1.35, 1.50};
  (B) Weighted 2-aux bound F_{G,K}^{(mu; theta)} on BSSC for mu in {1.01, 1.02};
  (C) 2-term Caratheodory mixtures on BSSC for mu in {1.50, 1.52, 1.54};
  (D) Contiguous gamma-partition covering [0.0004, 0.56] at mu = 1.52
      for the strict quantifier-order separation theorem (Theorem 3).

Writes proposals to `weighted_aux_params.json` (which `weighted_aux_certify.py`
independently verifies in pure-stdlib 55-digit outward-rounded Decimal arithmetic).
Also runs numerical demonstrations (Claim 5) on HLL's ternary-input channel T~
and an asymmetric binary-input DMBC Z(0.2)/revZ(0.5).
"""
from __future__ import annotations

import json
import os
import numpy as np
from scipy.optimize import brentq, root, minimize, linprog, minimize_scalar
from scipy.spatial import ConvexHull

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(HERE, "weighted_aux_params.json")

LN2 = np.log(2.0)


def h2_s(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -(x * np.log(x) + (1.0 - x) * np.log(1.0 - x)) / LN2


def h2p_s(x: float) -> float:
    return np.log((1.0 - x) / x) / LN2


def h2_v(x: np.ndarray) -> np.ndarray:
    x = np.clip(x, 0.0, 1.0)
    out = np.zeros_like(x, dtype=float)
    m = (x > 0.0) & (x < 1.0)
    out[m] = -(x[m] * np.log(x[m]) + (1.0 - x[m]) * np.log(1.0 - x[m])) / LN2
    return out


def IY(t: float) -> float:
    return h2_s(0.5 * t) - t


def IYp(t: float) -> float:
    return 0.5 * h2p_s(0.5 * t) - 1.0


def IZ(t: float) -> float:
    return h2_s(0.5 * (1.0 - t)) - (1.0 - t)


def IZp(t: float) -> float:
    return -0.5 * h2p_s(0.5 * (1.0 - t)) + 1.0


def IJ(t: float, g0: float, g1: float) -> float:
    q = (1.0 - t) * g0 + t * g1
    return h2_s(q) - (1.0 - t) * h2_s(g0) - t * h2_s(g1)


def IJp(t: float, g0: float, g1: float) -> float:
    q = (1.0 - t) * g0 + t * g1
    return (g1 - g0) * h2p_s(q) + h2_s(g0) - h2_s(g1)


def env1d(t: np.ndarray, f: np.ndarray):
    hull = []
    for i in range(len(t)):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            if (t[i2] - t[i1]) * (f[i] - f[i1]) - (f[i2] - f[i1]) * (t[i] - t[i1]) >= 0.0:
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(t, t[hull], f[hull]), hull


def get_bary(t: np.ndarray, hull: list[int], idx: int):
    pos = int(np.searchsorted(hull, idx))
    if pos < len(hull) and hull[pos] == idx:
        return [(idx, 1.0)]
    iL, iR = hull[pos - 1], hull[pos]
    wR = (t[idx] - t[iL]) / (t[iR] - t[iL])
    return [(iL, 1.0 - wR), (iR, wR)]


def upper_hull_chord_across(ts: np.ndarray, fs: np.ndarray, r_split: float):
    _, hull = env1d(ts, fs)
    for k in range(len(hull) - 1):
        if ts[hull[k]] < r_split and ts[hull[k + 1]] > r_split:
            return float(ts[hull[k]]), float(ts[hull[k + 1]])
    return 0.5 * r_split, 0.5 * (r_split + 1.0)


def exact_FJ_interior(mu: float, gam: float, g0: float, g1: float):
    r1 = brentq(lambda r: (IJp(r, g0, g1) - IYp(r)) * r - (IJ(r, g0, g1) - IY(r)), 0.05, 0.9999, xtol=1e-15)
    s1 = (IJ(r1, g0, g1) - IY(r1)) / r1
    r2 = brentq(lambda r: (IJp(r, g0, g1) - mu * IZp(r)) * (1.0 - r) + (IJ(r, g0, g1) - mu * IZ(r)), 1e-5, 0.95, xtol=1e-15)
    s2 = (IJ(r2, g0, g1) - mu * IZ(r2)) / (1.0 - r2)

    def f1L(t): return (1.0 - gam) * (IY(t) - IJ(t, g0, g1)) + s1 * t
    def f1Lp(t): return (1.0 - gam) * (IYp(t) - IJp(t, g0, g1)) + s1
    def f1R(t): return gam * (IJ(t, g0, g1) - IY(t))
    def f1Rp(t): return gam * (IJp(t, g0, g1) - IYp(t))
    ts1 = np.concatenate([[0.0], np.linspace(1e-4, r1 - 1e-4, 40), [r1], np.linspace(r1 + 1e-4, 1.0 - 1e-4, 40), [1.0]])
    fs1 = np.array([f1L(x) if x <= r1 else f1R(x) for x in ts1])
    x1L0, x1R0 = upper_hull_chord_across(ts1, fs1, r1)
    sol1 = root(lambda z: [f1Lp(z[0]) - f1Rp(z[1]), (f1R(z[1]) - f1L(z[0])) / (z[1] - z[0]) - f1Lp(z[0])],
                [x1L0, x1R0], tol=1e-15)
    x1L, x1R = float(sol1.x[0]), float(sol1.x[1])
    b1 = f1Lp(x1L)
    a1 = f1L(x1L) - b1 * x1L

    def f2L(t): return (1.0 - gam) * IJ(t, g0, g1) + (gam - mu) * IZ(t)
    def f2Lp(t): return (1.0 - gam) * IJp(t, g0, g1) + (gam - mu) * IZp(t)
    def f2R(t): return gam * (IZ(t) - IJ(t, g0, g1)) + s2 * (1.0 - t)
    def f2Rp(t): return gam * (IZp(t) - IJp(t, g0, g1)) - s2
    ts2 = np.concatenate([[0.0], np.linspace(1e-4, r2 - 1e-4, 40), [r2], np.linspace(r2 + 1e-4, 1.0 - 1e-4, 40), [1.0]])
    fs2 = np.array([f2L(x) if x <= r2 else f2R(x) for x in ts2])
    x2L0, x2R0 = upper_hull_chord_across(ts2, fs2, r2)
    sol2 = root(lambda z: [f2Lp(z[0]) - f2Rp(z[1]), (f2R(z[1]) - f2L(z[0])) / (z[1] - z[0]) - f2Lp(z[0])],
                [x2L0, x2R0], tol=1e-15)
    x2L, x2R = float(sol2.x[0]), float(sol2.x[1])
    b2 = f2Lp(x2L)
    a2 = f2L(x2L) - b2 * x2L

    pstar = float(brentq(lambda p: gam * IYp(p) + (mu - gam) * IZp(p) + b1 + b2, 0.05, 0.95, xtol=1e-15))
    Fval = gam * IY(pstar) + (mu - gam) * IZ(pstar) + a1 + a2 + (b1 + b2) * pstar
    return Fval, pstar, dict(r1=r1, s1=s1, r2=r2, s2=s2, x1L=x1L, x1R=x1R, a1=a1, b1=b1, x2L=x2L, x2R=x2R, a2=a2, b2=b2)


def design_part_A():
    """Design exact rational (mu, gamma, g0, g1) for weighted F_J on BSSC."""
    print("=== Designing Part A: Weighted F_J on BSSC ===")
    seeds = [
        ("1.01", [0.4861660785, 0.1837129571, 0.8052162705]),
        ("1.02", [0.4731360819, 0.1777154513, 0.8004761474]),
        ("1.05", [0.4380667054, 0.1610886182, 0.7868005751]),
        ("1.10", [0.3896595295, 0.1373690069, 0.7657915314]),
        ("1.20", [0.3163705038, 0.1014022431, 0.7298194801]),
        ("1.35", [0.2392453520, 0.0662167329, 0.6878432252]),
        ("1.50", [0.1843515592, 0.0442235270, 0.6559739034]),
    ]
    out = []
    for mu_s, init in seeds:
        mu = float(mu_s)
        # Fix clean 10-digit rational gamma, then re-optimize (g0, g1) to 15 digits at THAT exact gamma!
        gam_s = f"{init[0]:.10f}"
        gam = float(gam_s)
        s0 = np.array([[init[1], init[2]], [init[1] + 1e-6, init[2]], [init[1], init[2] + 1e-6]])
        res = minimize(lambda z: exact_FJ_interior(mu, gam, z[0], z[1])[0],
                       [init[1], init[2]], method="Nelder-Mead",
                       options={"initial_simplex": s0, "xatol": 1e-14, "fatol": 1e-16, "maxiter": 5000})
        g0_s = f"{res.x[0]:.14f}"
        g1_s = f"{res.x[1]:.14f}"
        Fval, pstar, ch = exact_FJ_interior(mu, gam, float(g0_s), float(g1_s))
        print(f"  mu={mu_s}: gam={gam_s}, g=({g0_s}, {g1_s}), F={Fval:.15f}, p*={pstar:.12f}")
        out.append({
            "mu": mu_s,
            "gamma": gam_s,
            "g0": g0_s,
            "g1": g1_s,
            "pstar_hint": f"{pstar:.14f}",
            "r1_hint": f"{ch['r1']:.14f}",
            "r2_hint": f"{ch['r2']:.14f}",
            "x1L_hint": f"{ch['x1L']:.14f}",
            "x1R_hint": f"{ch['x1R']:.14f}",
            "x2L_hint": f"{ch['x2L']:.14f}",
            "x2R_hint": f"{ch['x2R']:.14f}",
        })
    return out


def design_part_B():
    """Design exact rational weighted 2-aux F_{G,K} parameters at mu = 1.01, 1.02."""
    print("\n=== Designing Part B: Weighted F_{G,K} on BSSC ===")
    seeds = [
        ("1.01", "0.4858355291", "0.0001416087", "0.1726155367", "0.7939216830", "0.1945896997", "0.8163878448"),
        ("1.02", "0.4728498599", "0.0000856029", "0.1721526550", "0.7947483780", "0.1830234948", "0.8061027444"),
    ]
    out = []
    for mu_s, tm_s, tp_s, g0_s, g1_s, k0_s, k1_s in seeds:
        mu, tm, tp = float(mu_s), float(tm_s), float(tp_s)
        to = 1.0 - tm - tp
        g0, g1, k0, k1 = float(g0_s), float(g1_s), float(k0_s), float(k1_s)
        r1 = brentq(lambda r: (IJp(r, g0, g1) - IYp(r)) * r - (IJ(r, g0, g1) - IY(r)), 0.05, 0.9999, xtol=1e-15)
        s1 = (IJ(r1, g0, g1) - IY(r1)) / r1
        r2 = brentq(lambda r: (IJp(r, k0, k1) - mu * IZp(r)) * (1.0 - r) + (IJ(r, k0, k1) - mu * IZ(r)), 1e-5, 0.95, xtol=1e-15)
        s2 = (IJ(r2, k0, k1) - mu * IZ(r2)) / (1.0 - r2)
        def faL(t): return to * (IY(t) - IJ(t, g0, g1)) + s1 * t
        def faLp(t): return to * (IYp(t) - IJp(t, g0, g1)) + s1
        def faR(t): return (1.0 - to) * (IJ(t, g0, g1) - IY(t))
        def faRp(t): return (1.0 - to) * (IJp(t, g0, g1) - IYp(t))
        tsa = np.concatenate([[0.0], np.linspace(1e-4, r1 - 1e-4, 40), [r1], np.linspace(r1 + 1e-4, 1.0 - 1e-4, 40), [1.0]])
        fsa = np.array([faL(x) if x <= r1 else faR(x) for x in tsa])
        xaL0, xaR0 = upper_hull_chord_across(tsa, fsa, r1)
        sola = root(lambda z: [faLp(z[0]) - faRp(z[1]), (faR(z[1]) - faL(z[0])) / (z[1] - z[0]) - faLp(z[0])], [xaL0, xaR0], tol=1e-15)
        xaL, xaR = float(sola.x[0]), float(sola.x[1])
        ba = faLp(xaL); aa = faL(xaL) - ba * xaL

        def fcL(t): return (1.0 - tm) * IJ(t, k0, k1) + (tm - mu) * IZ(t)
        def fcLp(t): return (1.0 - tm) * IJp(t, k0, k1) + (tm - mu) * IZp(t)
        def fcR(t): return tm * (IZ(t) - IJ(t, k0, k1)) + s2 * (1.0 - t)
        def fcRp(t): return tm * (IZp(t) - IJp(t, k0, k1)) - s2
        tsc = np.concatenate([[0.0], np.linspace(1e-4, r2 - 1e-4, 40), [r2], np.linspace(r2 + 1e-4, 1.0 - 1e-4, 40), [1.0]])
        fsc = np.array([fcL(x) if x <= r2 else fcR(x) for x in tsc])
        xcL0, xcR0 = upper_hull_chord_across(tsc, fsc, r2)
        solc = root(lambda z: [fcLp(z[0]) - fcRp(z[1]), (fcR(z[1]) - fcL(z[0])) / (z[1] - z[0]) - fcLp(z[0])], [xcL0, xcR0], tol=1e-15)
        xcL, xcR = float(solc.x[0]), float(solc.x[1])
        bc = fcLp(xcL); ac = fcL(xcL) - bc * xcL

        tsb = np.linspace(0.0, 1.0, 400)
        def fb1(t): return tm * IJ(t, k0, k1) - (tm + tp) * IJ(t, g0, g1)
        def fb1p(t): return tm * IJp(t, k0, k1) - (tm + tp) * IJp(t, g0, g1)
        vals1 = np.array([fb1(x) for x in tsb])
        ratios1 = vals1[1:] / tsb[1:]
        k1_idx = int(np.argmax(ratios1)) + 1
        xb1 = float(brentq(lambda r: fb1p(r) * r - fb1(r), max(1e-6, tsb[max(1, k1_idx - 3)]), min(1 - 1e-6, tsb[min(len(tsb) - 2, k1_idx + 3)]), xtol=1e-15))
        bb1 = fb1(xb1) / xb1

        def fb2(t): return to * IJ(t, g0, g1) - (to + tp) * IJ(t, k0, k1)
        def fb2p(t): return to * IJp(t, g0, g1) - (to + tp) * IJp(t, k0, k1)
        vals2 = np.array([fb2(x) for x in tsb])
        ratios2 = vals2[:-1] / (1.0 - tsb[:-1])
        k2_idx = int(np.argmax(ratios2))
        xb2 = float(brentq(lambda r: fb2p(r) * (1.0 - r) + fb2(r), max(1e-6, tsb[max(1, k2_idx - 3)]), min(1 - 1e-6, tsb[min(len(tsb) - 2, k2_idx + 3)]), xtol=1e-15))
        s_b2 = fb2(xb2) / (1.0 - xb2)
        pstar = float(brentq(lambda p: (tm + tp) * IYp(p) + (mu - tm) * IZp(p) + ba + bc + bb1 - s_b2, 0.1, 0.9, xtol=1e-15))
        val = (tm + tp) * IY(pstar) + (mu - tm) * IZ(pstar) + aa + ac + s_b2 + (ba + bc + bb1 - s_b2) * pstar
        print(f"  mu={mu_s}: FGK={val:.15f} at p*={pstar:.12f}, xb1={xb1:.8f}, xb2={xb2:.8f}")
        out.append({
            "mu": mu_s, "tm": tm_s, "tp": tp_s,
            "g0": g0_s, "g1": g1_s, "k0": k0_s, "k1": k1_s,
            "r1_hint": f"{r1:.14f}", "r2_hint": f"{r2:.14f}",
            "xaL_hint": f"{xaL:.14f}", "xaR_hint": f"{xaR:.14f}",
            "xcL_hint": f"{xcL:.14f}", "xcR_hint": f"{xcR:.14f}",
            "xb1_hint": f"{xb1:.14f}", "xb2_hint": f"{xb2:.14f}",
            "pstar_hint": f"{pstar:.14f}",
        })
    return out


def design_part_C():
    """Design 2-term Caratheodory mixtures at mu = 1.50, 1.52, 1.54."""
    print("\n=== Designing Part C: 2-Term Caratheodory Mixtures ===")
    seeds = [
        ("1.50", "0.3270821813", "0.1881607188", "0.0450102400", "0.6575820723"),
        ("1.52", "0.5063188567", "0.1837870937", "0.0430857140", "0.6546625276"),
        ("1.54", "0.6957551741", "0.1795558870", "0.0412576830", "0.6518296306"),
    ]
    out = []
    for mu_s, al_s, gam_s, g0_s, g1_s in seeds:
        mu, al, gam, g0, g1 = float(mu_s), float(al_s), float(gam_s), float(g0_s), float(g1_s)
        xU = float(brentq(lambda r: (IYp(r) - mu * IZp(r)) * (1.0 - r) + (IY(r) - mu * IZ(r)), 0.001, 0.9, xtol=1e-15))
        sU = (IY(xU) - mu * IZ(xU)) / (1.0 - xU)
        _, _, ch = exact_FJ_interior(mu, gam, g0, g1)
        cY = (1.0 - al) * gam
        cZ = al * mu + (1.0 - al) * (mu - gam)
        c0 = al * sU + (1.0 - al) * (ch["a1"] + ch["a2"])
        c1 = -al * sU + (1.0 - al) * (ch["b1"] + ch["b2"])
        pm = float(brentq(lambda p: cY * IYp(p) + cZ * IZp(p) + c1, 0.1, 0.9, xtol=1e-15))
        val = cY * IY(pm) + cZ * IZ(pm) + c0 + c1 * pm
        print(f"  mu={mu_s}: Mix={val:.15f} at p*={pm:.12f}, xU={xU:.12f}")
        out.append({
            "mu": mu_s, "alpha": al_s, "gamma": gam_s, "g0": g0_s, "g1": g1_s,
            "xU_hint": f"{xU:.14f}",
            "r1_hint": f"{ch['r1']:.14f}", "r2_hint": f"{ch['r2']:.14f}",
            "x1L_hint": f"{ch['x1L']:.14f}", "x1R_hint": f"{ch['x1R']:.14f}",
            "x2L_hint": f"{ch['x2L']:.14f}", "x2R_hint": f"{ch['x2R']:.14f}",
            "pstar_hint": f"{pm:.14f}",
        })
    return out


def design_part_D():
    """Design contiguous gamma-partition covering [0.0004, 0.56] at mu = 1.52 above 0.510435."""
    print("\n=== Designing Part D: Contiguous gamma-partition at mu = 1.52 ===")
    mu = 1.52
    N_grid = 1000
    t_grid = np.linspace(0.0, 1.0, N_grid + 1)
    IY_g = h2_v(0.5 * t_grid) - t_grid
    IZ_g = h2_v(0.5 * (1.0 - t_grid)) - (1.0 - t_grid)
    th_grid = np.unique(np.concatenate([
        np.linspace(0.0, 1.0, 801),
        np.linspace(0.0, 0.02, 201),
        np.linspace(0.98, 1.0, 201),
    ]))
    A_ub = np.column_stack([th_grid, 1.0 - th_grid])

    def phi1_v(th, p):
        q = (1.0 - p) * th + p * (1.0 - th)
        t1 = np.where(th > 0, (1.0 - p) * th * np.log2(np.clip(th, 1e-300, 1.0)), 0.0)
        t2 = np.where(1.0 - th > 0, p * (1.0 - th) * np.log2(np.clip(1.0 - th, 1e-300, 1.0)), 0.0)
        tq = np.where(q > 0, q * np.log2(np.clip(q, 1e-300, 1.0)), 0.0)
        return t1 + t2 - tq

    def I_3(p0, p1):
        out = np.zeros_like(t_grid)
        for a, b in zip(p0, p1):
            if a <= 0.0 and b <= 0.0:
                continue
            q = (1.0 - t_grid) * a + t_grid * b
            t1 = (1.0 - t_grid) * a * np.log2(a) if a > 0.0 else 0.0
            t2 = t_grid * b * np.log2(b) if b > 0.0 else 0.0
            tq = np.where(q > 0.0, q * np.log2(np.clip(q, 1e-300, 1.0)), 0.0)
            out += t1 + t2 - tq
        return out

    def make_p4(x):
        th0, th1, th2, w2 = x
        if not (1e-5 < th0 < 0.499 and 0.501 < th1 < 0.999 and th1 < th2 <= 1.0 and 0.0 <= w2 < 1.5):
            return None
        r0 = 1.0 - w2 * th2
        r1 = 1.0 - w2 * (1.0 - th2)
        w0 = (th1 * (r0 + r1) - r0) / (th1 - th0)
        w1 = (r0 - th0 * (r0 + r1)) / (th1 - th0)
        if w0 < 0.0 or w1 < 0.0:
            return None
        return [w0 * th0, w1 * th1, w2 * th2], [w0 * (1.0 - th0), w1 * (1.0 - th1), w2 * (1.0 - th2)]

    def solve_at_gam(gam, init_x):
        def fobj(x):
            res_p = make_p4(x)
            if res_p is None:
                return 10.0
            IJ_g = I_3(*res_p)
            in1, _ = env1d(t_grid, IJ_g - IY_g)
            in2, _ = env1d(t_grid, IJ_g - mu * IZ_g)
            out1, _ = env1d(t_grid, (1.0 - gam) * (IY_g - IJ_g) + in1)
            out2, _ = env1d(t_grid, gam * (IZ_g - IJ_g) + in2)
            return float(np.max(gam * IY_g + (mu - gam) * IZ_g + out1 + out2))

        if 0.065 <= gam <= 0.180:
            starts = [init_x]
            if init_x[3] < 0.005 and gam < 0.165:
                starts.append((0.035, 0.680, 0.965, 0.08))
            best = None
            for s in starts:
                r = minimize(fobj, s, method="Nelder-Mead", options={"maxiter": 650, "xatol": 1e-7, "fatol": 1e-9})
                if best is None or r.fun < best[0]:
                    best = (r.fun, tuple(r.x))
            x_opt = best[1]
        else:
            r = minimize(lambda z: fobj([z[0], z[1], 0.999, 0.0]), [init_x[0], init_x[1]], method="Nelder-Mead",
                         options={"maxiter": 500, "xatol": 1e-7, "fatol": 1e-9})
            x_opt = (float(r.x[0]), float(r.x[1]), 0.999, 0.0)
        p0, p1 = make_p4(x_opt)
        IJ_g = I_3(p0, p1)
        in1, h_in1 = env1d(t_grid, IJ_g - IY_g)
        in2, h_in2 = env1d(t_grid, IJ_g - mu * IZ_g)
        out1, h_out1 = env1d(t_grid, (1.0 - gam) * (IY_g - IJ_g) + in1)
        out2, h_out2 = env1d(t_grid, gam * (IZ_g - IJ_g) + in2)
        F = gam * IY_g + (mu - gam) * IZ_g + out1 + out2
        idx_star = int(np.argmax(F))
        b_o1 = get_bary(t_grid, h_out1, idx_star)
        b_o2 = get_bary(t_grid, h_out2, idx_star)
        b_in1 = {i: get_bary(t_grid, h_in1, i) for i, _ in b_o1}
        b_in2 = {i: get_bary(t_grid, h_in2, i) for i, _ in b_o2}
        return x_opt, idx_star, b_o1, b_o2, b_in1, b_in2, float(F[idx_star])

    def eval_dual(gam_eval, idx_star, b_o1, b_o2, b_in1, b_in2):
        C0 = gam_eval * IY_g[idx_star] + (mu - gam_eval) * IZ_g[idx_star]
        w_map: dict[int, float] = {}
        for i, wi in b_o1:
            C0 += wi * (1.0 - gam_eval) * IY_g[i]
            w_map[i] = w_map.get(i, 0.0) - wi * (1.0 - gam_eval)
            for j, wj in b_in1[i]:
                C0 += wi * wj * (-IY_g[j])
                w_map[j] = w_map.get(j, 0.0) + wi * wj
        for i, wi in b_o2:
            C0 += wi * gam_eval * IZ_g[i]
            w_map[i] = w_map.get(i, 0.0) - wi * gam_eval
            for j, wj in b_in2[i]:
                C0 += wi * wj * (-mu * IZ_g[j])
                w_map[j] = w_map.get(j, 0.0) + wi * wj
        ell = np.zeros_like(th_grid)
        for i, wi in w_map.items():
            if abs(wi) > 1e-14 and 0 < i < len(t_grid) - 1:
                ell += wi * phi1_v(th_grid, t_grid[i])
        res = linprog([-1.0, -1.0], A_ub=A_ub, b_ub=ell, bounds=(None, None), method="highs")
        lam = res.x - 4e-6
        return float(C0 + lam[0] + lam[1]), [float(lam[0]), float(lam[1])]

    TARGET = 0.510425
    ga = 0.0004
    g_cur = (0.0004, 0.667, 0.999, 0.0)
    segs = []
    while ga < 0.56 - 1e-12:
        if ga < 0.01:
            step = 0.003
        elif ga < 0.06:
            step = 0.015
        elif ga < 0.18:
            step = 0.008
        elif ga < 0.25:
            step = 0.025
        else:
            step = 0.08
        gb = round(min(0.56, ga + step), 6)
        while True:
            gm = 0.5 * (ga + gb)
            gopt, idx_s, bo1, bo2, bi1, bi2, fv = solve_at_gam(gm, g_cur)
            Ba, lama = eval_dual(ga, idx_s, bo1, bo2, bi1, bi2)
            Bb, lamb = eval_dual(gb, idx_s, bo1, bo2, bi1, bi2)
            if min(Ba, Bb) >= TARGET:
                seg = {
                    "ga": f"{ga:.6f}",
                    "gb": f"{gb:.6f}",
                    "p_idx": idx_s,
                    "grid_N": N_grid,
                    "out1_idxs": [int(i) for i, _ in bo1],
                    "out2_idxs": [int(i) for i, _ in bo2],
                    "in1_idxs": {str(i): [int(j) for j, _ in bi1[i]] for i, _ in bo1},
                    "in2_idxs": {str(i): [int(j) for j, _ in bi2[i]] for i, _ in bo2},
                    "lam_a": [f"{lama[0]:.10f}", f"{lama[1]:.10f}"],
                    "lam_b": [f"{lamb[0]:.10f}", f"{lamb[1]:.10f}"],
                }
                segs.append(seg)
                print(f"  seg {len(segs):2d} [{ga:.6f}, {gb:.6f}]: Ba={Ba:.7f}, Bb={Bb:.7f} (midF={fv:.7f}, w2={gopt[3]:.3f})")
                g_cur = gopt
                ga = gb
                break
            gb = round(0.5 * (ga + gb), 6)
            if gb <= ga + 1e-6:
                raise RuntimeError(f"Partition stuck near ga={ga}, Ba={Ba}, Bb={Bb}, midF={fv}")
    print(f"  Total segments covering [0.0004, 0.56]: {len(segs)}")
    return segs


def run_claim5_demos():
    """Numerical demonstrations (Claim 5): asymmetric binary-input BC and HLL ternary T~."""
    print("\n=== Claim 5 Demos: General Asymmetric & Ternary-Input Channels ===")
    # 1. Truly asymmetric binary-input BC: Y = Z-channel(0.2), Z = rev-Z-channel(0.5)
    t = np.linspace(0.0, 1.0, 2001)
    def I_bin(g0, g1):
        q = (1.0 - t) * g0 + t * g1
        return h2_v(q) - (1.0 - t) * h2_s(g0) - t * h2_s(g1)
    IY_a = I_bin(0.0, 0.2)
    IZ_a = I_bin(0.5, 1.0)
    uv_a = float(np.max(np.minimum(IZ_a + env1d(t, IY_a - IZ_a)[0], IY_a + env1d(t, IZ_a - IY_a)[0])))
    for gam in [0.3, 0.5, 0.7]:
        def fj_a(x):
            g0, g1 = np.clip(x[0], 1e-5, 1 - 1e-5), np.clip(x[1], 1e-5, 1 - 1e-5)
            IJ_a = I_bin(g0, g1)
            e1, _ = env1d(t, (1.0 - gam) * (IY_a - IJ_a) + env1d(t, IJ_a - IY_a)[0])
            e2, _ = env1d(t, gam * (IZ_a - IJ_a) + env1d(t, IJ_a - IZ_a)[0])
            return gam * IY_a + (1.0 - gam) * IZ_a + e1 + e2
        rw = minimize(lambda x: float(np.max(fj_a(x))), [0.15, 0.75], method="Nelder-Mead", options={"maxiter": 1500})
        cw = fj_a(rw.x)
        iw = int(np.argmax(cw))
        rs = minimize(lambda x: float(fj_a(x)[iw]), rw.x, method="Nelder-Mead", options={"maxiter": 1500})
        print(f"  Asym Z(0.2)/revZ(0.5) (UV={uv_a:.8f}), gam={gam:.1f}: weak={rw.fun:.8f} (p*={t[iw]:.4f}), strong_at_p*={rs.fun:.8f}, gap={rw.fun - rs.fun:+.2e}")

    # 2. HLL ternary-input lifted channel T~ (nats) — Blackwell convex Frank-Wolfe check
    TY = np.array([
        [0.385361043864, 0.358548005177, 0.256090950959],
        [0.790302113033, 0.091025394735, 0.118672492232],
        [0.113168779849, 0.520687239901, 0.366143980250],
    ])
    TZ = np.array([
        [0.390396602690, 0.207292393713, 0.402311003597],
        [0.293627666338, 0.040944965497, 0.665427368165],
        [0.396880111705, 0.507497881167, 0.095622007128],
    ])
    LAM = 99999977198527428838942 / 1e23
    D0 = 20970790337007940 / 1e23
    D1 = 1830682234153118 / 1e23
    L = 2_000_000 * np.log(2.0)
    N = 80
    P = np.array([[i / N, j / N, (N - i - j) / N] for i in range(N + 1) for j in range(N + 1 - i)])
    P2 = P[:, :2]
    M = len(P)

    def h_nat(q):
        q = np.clip(q, 0.0, 1.0)
        out = np.zeros_like(q)
        m = q > 0
        out[m] = -q[m] * np.log(q[m])
        return out

    def mi3(W):
        return np.sum(h_nat(P @ W), axis=1) - P @ np.sum(h_nat(W), axis=1)

    IY3 = mi3(TY)
    IZ3 = mi3(TZ)
    SHAP = D0 * (h_nat(P[:, 0]) + h_nat(1 - P[:, 0]) + P[:, 0] * L) + D1 * (h_nat(P[:, 1]) + h_nat(1 - P[:, 1]) + P[:, 1] * L)

    def env2d(f):
        fmin = float(np.min(f)) - 1.0
        verts = np.vstack([np.column_stack([P2, f]), np.array([[0.0, 0.0, fmin], [1.0, 0.0, fmin], [0.0, 1.0, fmin]])])
        hull = ConvexHull(verts)
        eq = hull.equations[hull.equations[:, 2] > 1e-10]
        A = -eq[:, 0] / eq[:, 2]; B = -eq[:, 1] / eq[:, 2]; D = -eq[:, 3] / eq[:, 2]
        return np.min(P2[:, 0:1] * A[None, :] + P2[:, 1:2] * B[None, :] + D[None, :], axis=1)

    J_opus = np.array([[0.542770, 0.457230], [0.168083, 0.831917], [0.851619, 0.148381]])
    IJ3 = mi3(J_opus)
    F_opus = LAM * (0.5 * IY3 + 0.5 * IZ3 + env2d(0.5 * (IY3 - IJ3) + env2d(IJ3 - IY3)) + env2d(0.5 * (IZ3 - IJ3) + env2d(IJ3 - IZ3))) + SHAP
    idx_op = int(np.argmax(F_opus))
    print(f"  HLL T~ (N={N} simplex grid): Opus binary J F_J={F_opus[idx_op]:.9f} nats at p*={np.round(P[idx_op], 4)}")


def main():
    params = {
        "part_A": design_part_A(),
        "part_B": design_part_B(),
        "part_C": design_part_C(),
        "part_D": design_part_D(),
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(params, f, indent=2)
    print(f"\nSaved rational design proposals to {OUT_JSON}")
    run_claim5_demos()


if __name__ == "__main__":
    main()
