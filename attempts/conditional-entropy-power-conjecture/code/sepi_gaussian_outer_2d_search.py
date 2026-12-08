#!/usr/bin/env python3
"""Adversarial d=2 search: Gaussian outer summands X~N(0,A), Y~N(0,B) with
NON-proportional covariances, arbitrary common summand W = 2D Gaussian mixture.

Ratio R = N(X+W) N(Y+W) / ( N(X+Y+W) N(W) + sqrt(det A det B) ),  d = 2,
N(V) = exp(h(V))/(2 pi e)  (d=2 so exp(2h/d) = exp(h)).
All four sums are 2D Gaussian mixtures (component covariances S_k, S_k+A, S_k+B, S_k+A+B),
so entropies are computed by tensor-grid quadrature of -f log f with an adaptive box.

Usage: python3 sepi_gaussian_outer_2d_search.py SEED NSTARTS K [MODE]
MODE = free   : weights, means, covariances of W all free (collapses to Gaussian W; see log)
MODE = frozen : W has K equal-weight components at fixed well-separated means
                (K=2: +-e1; K=3: vertices of the unit equilateral triangle; K=4: unit square
                corners), each with its own free covariance with eigenvalues in [0.005, 0.25],
                so W is kept far from Gaussian; A, B free (eigenvalues in [e^-5, e^4]).
Not a certified computation; see the attempt file for what it does and does not establish.
"""
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

NG = 700  # grid points per axis


def ent_gm2(w, mu, S):
    """Differential entropy (nats) of 2D Gaussian mixture by grid quadrature."""
    sd = np.sqrt(np.array([np.diag(s) for s in S]))
    lo = (mu - 9 * sd).min(axis=0)
    hi = (mu + 9 * sd).max(axis=0)
    xs = np.linspace(lo[0], hi[0], NG)
    ys = np.linspace(lo[1], hi[1], NG)
    dx, dy = xs[1] - xs[0], ys[1] - ys[0]
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    P = np.stack([X.ravel(), Y.ravel()], 1)
    logs = []
    for wk, m, s in zip(w, mu, S):
        Si = np.linalg.inv(s)
        D = P - m
        q = np.einsum("ni,ij,nj->n", D, Si, D)
        logs.append(np.log(wk) - 0.5 * q - np.log(2 * np.pi) - 0.5 * np.log(np.linalg.det(s)))
    lf = logsumexp(np.array(logs), axis=0)
    f = np.exp(lf)
    mass = f.sum() * dx * dy
    return -(f * lf).sum() * dx * dy, mass


def spd(p):
    # p = (log l1, log l2, angle)
    c, s = np.cos(p[2]), np.sin(p[2])
    R = np.array([[c, -s], [s, c]])
    return R @ np.diag(np.exp(np.clip(p[:2], -5, 4))) @ R.T


FROZEN = {2: np.array([[1.0, 0], [-1.0, 0]]),
          3: np.array([[1.0, 0], [-0.5, np.sqrt(3) / 2], [-0.5, -np.sqrt(3) / 2]]),
          4: np.array([[1.0, 1.0], [1.0, -1.0], [-1.0, 1.0], [-1.0, -1.0]])}
MODE = "free"


def unpack_frozen(th, K):
    A = spd(th[0:3])
    B = spd(th[3:6])
    w = np.full(K, 1.0 / K)
    mu = FROZEN[K]
    S = []
    for k in range(K):
        p = th[6 + 3 * k: 9 + 3 * k].copy()
        p[:2] = np.clip(p[:2], np.log(0.005), np.log(0.25))
        S.append(spd(p))
    return A, B, w, mu, S


def unpack(th, K):
    if MODE == "frozen":
        return unpack_frozen(th, K)
    i = 0
    A = spd(th[i:i + 3]); i += 3
    B = spd(th[i:i + 3]); i += 3
    logits = np.concatenate([[0.0], th[i:i + K - 1]]); i += K - 1
    w = np.exp(logits - logsumexp(logits))
    mu = np.clip(th[i:i + 2 * K].reshape(K, 2), -4, 4); i += 2 * K
    S = []
    for k in range(K):
        p = th[i:i + 3].copy(); i += 3
        p[:2] = np.clip(p[:2], np.log(0.02), np.log(4.0))  # component variances in [0.02, 4]
        S.append(spd(p))
    return A, B, w, mu, S


def ratio(th, K, full=False):
    A, B, w, mu, S = unpack(th, K)
    hW, m0 = ent_gm2(w, mu, S)
    hXW, m1 = ent_gm2(w, mu, [s + A for s in S])
    hYW, m2 = ent_gm2(w, mu, [s + B for s in S])
    hV, m3 = ent_gm2(w, mu, [s + A + B for s in S])
    c = 2 * np.pi * np.e
    N = lambda h: np.exp(h) / c
    lhs = N(hXW) * N(hYW)
    rhs = N(hV) * N(hW) + np.sqrt(np.linalg.det(A) * np.linalg.det(B))
    if full:
        return lhs / rhs, (m0, m1, m2, m3), (A, B, w, mu, S)
    return lhs / rhs


def main():
    global MODE
    seed, nst, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 4:
        MODE = sys.argv[4]
    rng = np.random.default_rng(seed)
    dim = 6 + (K - 1) + 2 * K + 3 * K if MODE == "free" else 6 + 3 * K
    best = []
    for r in range(nst):
        th0 = rng.normal(size=dim)
        th0[0:2] = rng.uniform(-3, 3, 2)
        th0[3:5] = rng.uniform(-3, 3, 2)
        if MODE == "free":
            th0[6 + K - 1:6 + K - 1 + 2 * K] = rng.uniform(-3, 3, 2 * K)
        else:
            th0[6:] = rng.uniform(-4, -1.5, 3 * K)
        res = minimize(ratio, th0, args=(K,), method="Powell",
                       options={"maxfev": 1500, "xtol": 1e-4, "ftol": 1e-9})
        R, masses, (A, B, w, mu, S) = ratio(res.x, K, full=True)
        best.append(R)
        print(f"start {r}: R-1 = {R-1:+.3e}  masses min={min(masses):.8f} max={max(masses):.8f}  "
              f"eigA={np.linalg.eigvalsh(A).round(3)} eigB={np.linalg.eigvalsh(B).round(3)} "
              f"comm={np.linalg.norm(A@B-B@A):.2e} w={w.round(3)}", flush=True)
    print(f"min R-1 over {nst} starts: {min(best)-1:+.3e}")


if __name__ == "__main__":
    main()
