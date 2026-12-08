#!/usr/bin/env python3
"""Adversarial d=2 search of the first-order (Y -> 0) necessary condition with Gaussian X.

For X ~ N(0, A) and Y ~ N(0, uB), u -> 0, the strong EPI forces (optimizing over B)
    F(W, A) = N(W) N(W+X) det(J(W) - J(W+X))^{1/d} / det(A)^{1/d} >= 1.
By a common linear change of variables we may take A = I; W ranges over 2D Gaussian
mixtures with K components and arbitrary component covariances (this family is closed
under linear maps, so the reduction loses nothing within it).
Gaussian W gives F = 1 identically, so a value F < 1 (beyond quadrature error) would
produce a counterexample to the strong EPI with Gaussian outer summands.

Usage: python3 sepi_fisher_boundary_2d_search.py SEED NSTARTS K [MODE]
MODE = free   : A = I, W an arbitrary K-component mixture (collapses to Gaussian W, F = 1).
MODE = frozen : W has K equal-weight components at fixed means (as in
                sepi_gaussian_outer_2d_search.py), component covariance eigenvalues in
                [0.005, 0.25]; A free with eigenvalues in [e^-5, e^4].
"""
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp

NG = 700


def ent_fisher_gm2(w, mu, S):
    sd = np.sqrt(np.array([np.diag(s) for s in S]))
    lo = (mu - 9 * sd).min(axis=0)
    hi = (mu + 9 * sd).max(axis=0)
    xs = np.linspace(lo[0], hi[0], NG)
    ys = np.linspace(lo[1], hi[1], NG)
    dA = (xs[1] - xs[0]) * (ys[1] - ys[0])
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    P = np.stack([X.ravel(), Y.ravel()], 1)
    logs, grads = [], []
    for wk, m, s in zip(w, mu, S):
        Si = np.linalg.inv(s)
        D = P - m
        q = np.einsum("ni,ij,nj->n", D, Si, D)
        logs.append(np.log(wk) - 0.5 * q - np.log(2 * np.pi) - 0.5 * np.log(np.linalg.det(s)))
        grads.append(-D @ Si)  # grad log of component
    L = np.array(logs)
    lf = logsumexp(L, axis=0)
    post = np.exp(L - lf)  # posterior weights
    score = np.einsum("kn,kni->ni", post, np.array(grads))
    f = np.exp(lf)
    h = -(f * lf).sum() * dA
    J = np.einsum("n,ni,nj->ij", f, score, score) * dA
    return h, J, f.sum() * dA


def spd(p, lo=-5, hi=4):
    c, s = np.cos(p[2]), np.sin(p[2])
    R = np.array([[c, -s], [s, c]])
    return R @ np.diag(np.exp(np.clip(p[:2], lo, hi))) @ R.T


def unpack(th, K):
    logits = np.concatenate([[0.0], th[:K - 1]])
    w = np.exp(logits - logsumexp(logits))
    mu = np.clip(th[K - 1:3 * K - 1].reshape(K, 2), -5, 5)
    S = [spd(th[3 * K - 1 + 3 * k: 3 * K + 2 + 3 * k], np.log(0.02), np.log(4.0)) for k in range(K)]
    return w, mu, S


FROZEN = {2: np.array([[1.0, 0], [-1.0, 0]]),
          3: np.array([[1.0, 0], [-0.5, np.sqrt(3) / 2], [-0.5, -np.sqrt(3) / 2]]),
          4: np.array([[1.0, 1.0], [1.0, -1.0], [-1.0, 1.0], [-1.0, -1.0]])}
MODE = "free"


def F(th, K, full=False):
    if MODE == "frozen":
        A = spd(th[0:3])
        w = np.full(K, 1.0 / K)
        mu = FROZEN[K]
        S = [spd(th[3 + 3 * k: 6 + 3 * k], np.log(0.005), np.log(0.25)) for k in range(K)]
    else:
        A = np.eye(2)
        w, mu, S = unpack(th, K)
    h0, J0, m0 = ent_fisher_gm2(w, mu, S)
    h1, J1, m1 = ent_fisher_gm2(w, mu, [s + A for s in S])
    c = 2 * np.pi * np.e
    Kmat = J0 - J1
    dk = np.linalg.det(Kmat)
    if dk <= 0:
        return 10.0
    val = np.exp(h0) / c * np.exp(h1) / c * np.sqrt(dk) / np.sqrt(np.linalg.det(A))
    if full:
        return val, (m0, m1), (w, mu, S), np.linalg.eigvalsh(Kmat)
    return val


def main():
    global MODE
    seed, nst, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    if len(sys.argv) > 4:
        MODE = sys.argv[4]
    rng = np.random.default_rng(seed)
    dim = (K - 1) + 2 * K + 3 * K if MODE == "free" else 3 + 3 * K
    vals = []
    for r in range(nst):
        th0 = rng.normal(size=dim)
        if MODE == "free":
            th0[K - 1:3 * K - 1] = rng.uniform(-3, 3, 2 * K)
            th0[3 * K - 1:] = rng.uniform(-3, 1.3, 3 * K)
        else:
            th0[0:2] = rng.uniform(-3, 3, 2)
            th0[3:] = rng.uniform(-4, -1.5, 3 * K)
        res = minimize(F, th0, args=(K,), method="Powell",
                       options={"maxfev": 2000, "xtol": 1e-4, "ftol": 1e-10})
        v, masses, (w, mu, S), ek = F(res.x, K, full=True)
        if MODE == "frozen":
            print("   A eig:", np.linalg.eigvalsh(spd(res.x[0:3])).round(4), "angle", round(res.x[2] % np.pi, 3))
        vals.append(v)
        print(f"start {r}: F-1 = {v-1:+.3e} masses={np.round(masses, 9)} w={w.round(3)} "
              f"eig(J0-J1)={ek.round(4)}", flush=True)
    print(f"min F-1 over {nst} starts: {min(vals)-1:+.3e}")


if __name__ == "__main__":
    main()
