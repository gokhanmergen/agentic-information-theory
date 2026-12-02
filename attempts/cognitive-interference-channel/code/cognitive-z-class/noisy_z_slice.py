#!/usr/bin/env python3
"""HEURISTIC exploration (Claim 9 of the attempt; not a proof, not certified).

Noisy cognitive Z channel N (Lean indexing, outside the class Z*):
    X1, X2 in {0,1};  Y1 = X1 xor N1, N1 ~ Bern(DELTA)       (primary link, noisy BSC)
    Y2 = X2 xor (X1 * Z), Z ~ Bern(QZ)                      (X1 = 1 switches on noise)
On the slice R1 = T_max = 1 - h(DELTA) (forces X1 uniform) we estimate by multistart
local optimisation over |V| = KV, |U| = KU:
    inner  r_in  = sup min(A_X, A_X + I(V;Y2) - I(V;Y1))              (frozen region, Claim 1)
    outer  r_out = sup min(A_Y, A_Y + I(V;Y2) - I(V;Y1), I(X2;Y2|X1))  (Claim 2)
The inner value found is a valid lower bound on the frozen region's slice value (up to
floating point); the outer value found is a lower estimate of the outer bound's sup.
Neither is an upper bound.  Seed and parameters below.

Run: python3 noisy_z_slice.py [DELTA QZ]   (numpy, scipy; about 5 minutes per run)
Recorded runs: defaults (0.1, 0.5) and (0.1, 0.25).
"""
import sys
import numpy as np
from scipy.optimize import minimize

# optional command-line override: python3 noisy_z_slice.py DELTA QZ
DELTA, QZ = (float(sys.argv[1]), float(sys.argv[2])) if len(sys.argv) == 3 else (0.1, 0.5)
KV, KU = 2, 4
STARTS = 60
SEED = 20261201


def channel():
    W = np.zeros((2, 2, 2, 2))      # x1 x2 y1 y2
    for x1 in range(2):
        for x2 in range(2):
            for n in range(2):
                pn = DELTA if n else 1 - DELTA
                y1 = x1 ^ n
                if x1 == 0:
                    W[x1, x2, y1, x2] += pn
                else:
                    W[x1, x2, y1, x2] += pn * (1 - QZ)
                    W[x1, x2, y1, x2 ^ 1] += pn * QZ
    return W


W = channel()


def H(p, axes):
    other = tuple(i for i in range(p.ndim) if i not in axes)
    m = p.sum(axis=other) if other else p
    m = m[m > 1e-300]
    return float(-(m * np.log2(m)).sum())


def cmi(p, A, B, C):
    return H(p, A + C) + H(p, B + C) - H(p, A + B + C) - H(p, C)


def softmax(z, axis):
    z = z - z.max(axis=axis, keepdims=True)
    e = np.exp(z)
    return e / e.sum(axis=axis, keepdims=True)


def build(theta):
    """X1 uniform; p(v,u|x1) free; p(x2|v,u,x1) free."""
    n1 = 2 * KV * KU
    pvu = softmax(theta[:n1].reshape(2, KV * KU), 1).reshape(2, KV, KU)   # [x1,v,u]
    px2 = softmax(theta[n1:].reshape(KV, KU, 2, 2), 3)                    # [v,u,x1,x2]
    p = 0.5 * pvu.transpose(1, 2, 0)[:, :, :, None] * px2               # [v,u,x1,x2]
    return p[..., None, None] * W[None, None]                            # [v,u,x1,x2,y1,y2]


V, U, X1, X2, Y1, Y2 = range(6)


def vals(J):
    common = cmi(J, [U], [Y2], [V])
    ax = common - cmi(J, [U], [X1], [V])
    ay = common - cmi(J, [U], [Y1], [V])
    d = cmi(J, [V], [Y2], []) - cmi(J, [V], [Y1], [])
    wva = cmi(J, [X2], [Y2], [X1])
    return min(ax, ax + d), min(ay, ay + d, wva)


def run(which, rng):
    best, bt = -np.inf, None
    n = 2 * KV * KU + KV * KU * 4
    for _ in range(STARTS):
        th0 = rng.normal(scale=3.0, size=n)
        f = lambda th: -vals(build(th))[which]
        r = minimize(f, th0, method='Nelder-Mead',
                     options=dict(maxiter=6000, maxfev=6000, xatol=1e-7, fatol=1e-10))
        r = minimize(f, r.x, method='Powell', options=dict(maxiter=4000, xtol=1e-7, ftol=1e-11))
        if -r.fun > best:
            best, bt = -r.fun, r.x
    return best, bt


if __name__ == '__main__':
    rng = np.random.default_rng(SEED)
    h = lambda x: -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    print(f"DELTA={DELTA} QZ={QZ} |V|={KV} |U|={KU} starts={STARTS} seed={SEED}")
    print(f"T_max = 1 - h(DELTA) = {1 - h(DELTA):.6f};  WVA cap I(X2;Y2|X1) <= {1 - h(QZ) / 2 if 0 < QZ < 1 else 0.5:.6f}")
    r_in, t_in = run(0, rng)
    r_out, t_out = run(1, rng)
    print(f"inner slice estimate r_in  = {r_in:.6f}   (outer-bound value at the same p: {vals(build(t_in))[1]:.6f})")
    print(f"outer slice estimate r_out = {r_out:.6f}  (inner value at the same p: {vals(build(t_out))[0]:.6f})")
    print(f"estimated gap r_out - r_in = {r_out - r_in:.6f}  (heuristic; not certified)")
