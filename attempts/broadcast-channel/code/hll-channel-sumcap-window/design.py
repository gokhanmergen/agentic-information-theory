#!/usr/bin/env python3
"""Floating-point DESIGN of the outer-bound certificates for HLL's lifted channel T~.

Nothing here is trusted: this script only proposes rational parameters (an auxiliary channel J,
a weight theta, affine majorants and an evaluation point) and writes them to
certificate_params.json.  `certify.py` then re-checks every inequality with exact rationals and
Arb balls.  A poor design can only make the certified bound weaker, never wrong.

Functionals (nats; p in the ternary simplex; I1 = I(X;Y), I2 = I(X;Z), IJ = I(X;J); C = upper
concave envelope over the simplex; shaping(p) = d0 [h2(p0) + p0 L] + d1 [h2(p1) + p1 L]):
  UV   : Phi_UV(p) = lam [theta (I2 + C[I1-I2]) + (1-theta) (I1 + C[I2-I1])](p) + shaping(p)
  J    : Phi_J(p)  = lam [I1/2 + I2/2 + C[D/2 + C[-D]] + C[D'/2 + C[-D']]](p) + shaping(p),
         D = I1 - IJ, D' = I2 - IJ.
Usage: python design.py [grid_n]   (default 300; deterministic, no randomness)
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import minimize, minimize_scalar
from scipy.spatial import ConvexHull

import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hll_data as HD  # noqa: E402

NG = int(sys.argv[1]) if (__name__ == "__main__" and len(sys.argv) > 1) else 300
TY = np.array([[float(v) for v in r] for r in HD.TY])
TZ = np.array([[float(v) for v in r] for r in HD.TZ])
LAM, D0, D1 = float(HD.LAM), float(HD.D0), float(HD.D1)
L = HD.MEXP * np.log(2.0)

# auxiliary channel J (binary output), found by Nelder-Mead on a 120-grid (see README of the
# attempt); rounded to 6 decimals, rows sum to 1 exactly.
J_S = [["0.542770", "0.457230"], ["0.168083", "0.831917"], ["0.851619", "0.148381"]]
TJ = np.array([[float(v) for v in r] for r in J_S])


def hh(x):
    x = np.clip(x, 1e-300, None)
    return -x * np.log(x)


def Ifun(P, T):
    P = np.atleast_2d(P)
    return hh(P @ T).sum(-1) - (P * hh(T).sum(1)).sum(-1)


def grid(n):
    a, b = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
    m = a + b <= n
    a, b = a[m], b[m]
    return np.c_[a, b, n - a - b].astype(float) / n


def patch(center, radius, step):
    """points of the simplex within an (l_inf) box around center (p0,p1)."""
    xs = np.arange(center[0] - radius, center[0] + radius + step / 2, step)
    ys = np.arange(center[1] - radius, center[1] + radius + step / 2, step)
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    X, Y = X.ravel(), Y.ravel()
    m = (X >= 0) & (Y >= 0) & (X + Y <= 1)
    return np.c_[X[m], Y[m], 1 - X[m] - Y[m]]


class Env:
    """Upper concave envelope of sampled values (exact for the sample set)."""

    def __init__(self, P, vals):
        hull = ConvexHull(np.c_[P[:, :2], vals])
        eq = hull.equations
        m = eq[:, 2] > 1e-12
        up = eq[m]
        self.simp = hull.simplices[m]
        self.A = -up[:, 0] / up[:, 2]
        self.B = -up[:, 1] / up[:, 2]
        self.C = -up[:, 3] / up[:, 2]
        self.P = P

    def planes_at(self, X):
        """index of the active (minimising) plane at each point of X (chunked)."""
        X = np.atleast_2d(X)
        out = np.empty(len(X), int)
        for s in range(0, len(X), 256):
            Z = self.A[None] * X[s:s + 256, 0:1] + self.B[None] * X[s:s + 256, 1:2] + self.C[None]
            out[s:s + 256] = Z.argmin(1)
        return out

    def __call__(self, X):
        k = self.planes_at(X)
        X = np.atleast_2d(X)
        return self.A[k] * X[:, 0] + self.B[k] * X[:, 1] + self.C[k]


def plane_homog(A, B, C):
    """z = A p0 + B p1 + C  ->  homogeneous coefficients (a0,a1,a2) with z = sum a_x p_x."""
    return np.array([A + C, B + C, C])


def max_violation(fun, plane, P0):
    """max over the simplex of fun(p) - plane.p, by grid + local polish (float, untrusted)."""
    t = np.linspace(0, 1, 200001)[:, None]
    z = np.zeros_like(t)
    edges = np.vstack([np.c_[t, 1 - t, z], np.c_[t, z, 1 - t], np.c_[z, t, 1 - t]])
    best = (fun(edges) - edges @ plane).max()      # contacts often sit on the boundary
    v = fun(P0) - P0 @ plane
    best = max(best, v.max())
    for i in np.argsort(-v)[:12]:
        x0 = P0[i, :2]

        def neg(x):
            x = np.clip(x, 0, 1)
            if x.sum() > 1:
                x = x / x.sum()
            p = np.array([x[0], x[1], 1 - x[0] - x[1]])
            return -(fun(p[None])[0] - p @ plane)
        r = minimize(neg, x0, method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-15, "maxiter": 4000})
        best = max(best, -r.fun)
    return best


def support_plane(fun, p, base_n=NG, refine=True):
    """approximate supporting plane of C[fun] at p, using a grid refined near the contact points."""
    P = grid(base_n)
    E = Env(P, fun(P))
    k = E.planes_at(p[None])[0]
    if refine:
        verts = E.P[E.simp[k]]
        extra = [patch(v[:2], 3.0 / base_n, 0.1 / base_n) for v in verts]
        P2 = np.vstack([P] + extra)
        E = Env(P2, fun(P2))
        k = E.planes_at(p[None])[0]
    plane = plane_homog(E.A[k], E.B[k], E.C[k])
    return plane, E.P[E.simp[k]]


def to_frac(x, den=10**15):
    return Fr(round(float(x) * den), den)


def frac_s(f):
    f = Fr(f)
    return "%d/%d" % (f.numerator, f.denominator)


def shaping(P):
    return D0 * (hh(P[:, 0]) + hh(1 - P[:, 0]) + P[:, 0] * L) + D1 * (hh(P[:, 1]) + hh(1 - P[:, 1]) + P[:, 1] * L)


def argmax_concave(fun):
    """maximise a smooth concave function on the simplex (float)."""
    P = grid(200)
    i = np.argmax(fun(P))
    x0 = P[i, :2]

    def neg(x):
        p = np.array([[x[0], x[1], 1 - x[0] - x[1]]])
        if (p < 0).any():
            return 1e9
        return -fun(p)[0]
    r = minimize(neg, x0, method="Nelder-Mead", options={"xatol": 1e-13, "fatol": 1e-16, "maxiter": 20000})
    return np.array([r.x[0], r.x[1], 1 - r.x[0] - r.x[1]]), -r.fun


def design_base():
    """Base channel T (no lifting): C_sum(T) <= max_p [I2 + l](p) with l >= I1 - I2 tangent
    (in the face p0 = 0) at the maximiser of I1, which lies on that face."""
    t = minimize_scalar(lambda t: -Ifun(np.array([[0, t, 1 - t]]), TY)[0], bounds=(0.3, 0.7),
                        method="bounded", options={"xatol": 1e-14}).x
    # polish with 40-digit Newton on the face derivative (mpmath), then round to 1e-18
    import mpmath as mpm
    mpm.mp.dps = 40
    TYm = [[mpm.mpf(str(v)) for v in r] for r in HD.TY]
    TZm = [[mpm.mpf(str(v)) for v in r] for r in HD.TZ]

    def face_I_and_d(T, t):
        y = [t * T[1][j] + (1 - t) * T[2][j] for j in range(3)]
        HR = [-sum(v * mpm.log(v) for v in T[x]) for x in range(3)]
        val = -sum(v * mpm.log(v) for v in y) - t * HR[1] - (1 - t) * HR[2]
        d1 = -sum((T[1][j] - T[2][j]) * mpm.log(y[j]) for j in range(3)) - HR[1] + HR[2]
        d2 = -sum((T[1][j] - T[2][j]) ** 2 / y[j] for j in range(3))
        return val, d1, d2
    tm = mpm.mpf(t)
    for _ in range(8):
        _, d1, d2 = face_I_and_d(TYm, tm)
        tm = tm - d1 / d2
    te = Fr(int(mpm.nint(tm * 10**18)), 10**18)
    tf = float(te)
    f = lambda X: Ifun(X, TY) - Ifun(X, TZ)                       # noqa: E731
    tq = mpm.mpf(te.numerator) / te.denominator
    vy, dy, _ = face_I_and_d(TYm, tq)
    vz, dz, _ = face_I_and_d(TZm, tq)
    fe = float(vy - vz)
    slope = float(dy - dz)
    a2 = fe - slope * tf
    a1 = a2 + slope
    P = grid(NG)
    m = P[:, 0] > 0
    a0 = ((f(P[m]) - P[m, 1] * a1 - P[m, 2] * a2) / P[m, 0]).max() + 0.01
    pl = np.array([a0, a1, a2])
    v = max_violation(f, pl, P)
    pl = pl + max(v, 0) + 1e-12
    pl_q = [to_frac(c, 10**18) + Fr(1, 10**17) for c in pl]
    print("base: I1 maximiser on face p0=0 at t=%.15f, I1=%.15f; tangent plane raised by %.3e"
          % (tf, Ifun(np.array([[0, tf, 1 - tf]]), TY)[0], v))
    return {"p_eval": ["0", frac_s(te)], "l": [frac_s(c) for c in pl_q]}


def main():
    out = {"grid_n": NG, "J": J_S}
    P = grid(NG)
    f_ab = lambda X: Ifun(X, TY) - Ifun(X, TZ)       # noqa: E731
    f_ba = lambda X: Ifun(X, TZ) - Ifun(X, TY)       # noqa: E731

    # ---------------- UV ----------------
    Ea, Eb = Env(P, f_ab(P)), Env(P, f_ba(P))
    A_ = Ifun(P, TZ) + Ea(P)
    B_ = Ifun(P, TY) + Eb(P)
    sh = shaping(P)
    uvmin = (LAM * np.minimum(A_, B_) + sh)
    print("grid UV (min form) max = %.10f at %s" % (uvmin.max(), P[uvmin.argmax()]))
    res = minimize_scalar(lambda t: (LAM * (t * A_ + (1 - t) * B_) + sh).max(), bounds=(0, 1),
                          method="bounded", options={"xatol": 1e-6})
    theta = to_frac(res.x, 10**6)
    print("theta = %s, grid UV (theta form) max = %.10f" % (theta, res.fun))
    tot = LAM * (float(theta) * A_ + (1 - float(theta)) * B_) + sh
    p_uv = P[tot.argmax()]
    la, _ = support_plane(f_ab, p_uv)
    lb, _ = support_plane(f_ba, p_uv)
    va = max_violation(f_ab, la, P)
    vb = max_violation(f_ba, lb, P)
    la = la + max(va, 0) + 1e-10
    lb = lb + max(vb, 0) + 1e-10
    print("UV planes raised by %.3e, %.3e" % (va, vb))
    la_q = [to_frac(v) for v in la]
    lb_q = [to_frac(v) for v in lb]
    # rounding to 1e-15 may lower a coefficient by <= 5e-16; add 1e-15 to stay above
    la_q = [v + Fr(1, 10**15) for v in la_q]
    lb_q = [v + Fr(1, 10**15) for v in lb_q]
    t = float(theta)
    phi_uv = lambda X: (LAM * (t * (Ifun(X, TZ) + X @ np.array([float(v) for v in la_q]))   # noqa: E731
                               + (1 - t) * (Ifun(X, TY) + X @ np.array([float(v) for v in lb_q]))) + shaping(X))
    pst, val = argmax_concave(phi_uv)
    print("UV certificate design: Phi_UV max = %.12f at %s" % (val, pst))
    out["UV"] = {"theta": frac_s(theta), "l_a": [frac_s(v) for v in la_q], "l_b": [frac_s(v) for v in lb_q],
                 "p_eval": [frac_s(to_frac(pst[0])), frac_s(to_frac(pst[1]))], "float_value": val}

    # ---------------- J-bound ----------------
    IJ = lambda X: Ifun(X, TJ)                                    # noqa: E731
    mD = lambda X: IJ(X) - Ifun(X, TY)                            # -D
    mDp = lambda X: IJ(X) - Ifun(X, TZ)                           # -D'
    res_J = {}
    # pass 0: locate optimum and the contact points of the outer envelopes (exact grid envelopes)
    E1, E2 = Env(P, mD(P)), Env(P, mDp(P))
    g1 = -0.5 * mD(P) + E1(P)
    g2 = -0.5 * mDp(P) + E2(P)
    G1, G2 = Env(P, g1), Env(P, g2)
    phi0 = LAM * (0.5 * Ifun(P, TY) + 0.5 * Ifun(P, TZ) + G1(P) + G2(P)) + sh
    pJ = P[phi0.argmax()]
    print("grid J-bound max = %.10f at %s" % (phi0.max(), pJ))
    for tag, mfun, E, G, sign in (("1", mD, E1, G1, None), ("2", mDp, E2, G2, None)):
        k = G.planes_at(pJ[None])[0]
        vs = G.P[G.simp[k]]                       # support points of the g-envelope at pJ
        # sample points where the inner majorant m must be accurate: around each v; plus coarse
        samples = [grid(12)]
        for v in vs:
            samples.append(patch(v[:2], 0.03, 0.003))
        S = np.vstack(samples)
        # pass 1/2: envelope of -D on the base grid refined around the contact vertices of the
        # planes active at the samples
        kk = np.unique(E.planes_at(S))
        cverts = np.unique(E.simp[kk].ravel())
        extra = [patch(E.P[i, :2], 2.0 / NG, 0.2 / NG) for i in cverts]
        P2 = np.vstack([P] + extra)
        E_ref = Env(P2, mfun(P2))
        kk = np.unique(E_ref.planes_at(S))
        planes = []
        for i in kk:
            pl = plane_homog(E_ref.A[i], E_ref.B[i], E_ref.C[i])
            v = max_violation(mfun, pl, P)
            pl = pl + max(v, 0) + 1e-10
            planes.append([to_frac(c) + Fr(1, 10**15) for c in pl])
        # dedupe
        uniq = {tuple(p): p for p in planes}
        planes = list(uniq.values())
        Pl = np.array([[float(c) for c in p] for p in planes])
        print("J%s: %d inner planes" % (tag, len(planes)))
        Dfun = (lambda X, mfun=mfun: -0.5 * mfun(X))           # D/2  (D = -mfun)

        def gfun(X, Dfun=Dfun, Pl=Pl):
            X = np.atleast_2d(X)
            return Dfun(X) + (X @ Pl.T).min(1)
        lo, _ = support_plane(gfun, pJ)
        vv = max_violation(gfun, lo, P)
        lo = lo + max(vv, 0) + 1e-10
        lo_q = [to_frac(c) + Fr(1, 10**15) for c in lo]
        print("J%s: outer plane raised by %.3e" % (tag, vv))
        res_J["inner" + tag] = [[frac_s(c) for c in p] for p in planes]
        res_J["outer" + tag] = [frac_s(c) for c in lo_q]
    l1 = np.array([float(Fr(c)) for c in res_J["outer1"]])
    l2 = np.array([float(Fr(c)) for c in res_J["outer2"]])
    phi_J = lambda X: LAM * (0.5 * Ifun(X, TY) + 0.5 * Ifun(X, TZ) + X @ l1 + X @ l2) + shaping(X)   # noqa: E731
    pst, val = argmax_concave(phi_J)
    print("J certificate design: Phi_J max = %.12f at %s" % (val, pst))
    res_J["p_eval"] = [frac_s(to_frac(pst[0])), frac_s(to_frac(pst[1]))]
    res_J["float_value"] = val
    out["Jbound"] = res_J
    out["base"] = design_base()
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate_params.json"), "w"), indent=1)
    print("wrote certificate_params.json")


if __name__ == "__main__":
    main()
