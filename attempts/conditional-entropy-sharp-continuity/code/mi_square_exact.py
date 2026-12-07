"""Checks for the exact MI modulus at square input alphabets d = k^2.

Attempt: attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-square-exact-mi.md

All logs natural (nats) unless noted.  Seed 20261207.
  1. chain check on random compressed pairs (P = diag p, Q on [d]x[d], TV <= eps):
       DI := H(p) - I(Q) <= J := H(p) - L(Q) <= Const + sum_i psi_i <= 2h(eps) + 2 eps ln(k-1)
     for d = k^2, k = 2, 3, eps <= 1 - 1/k;
  2. per-letter certificate: sup psi = eps/(k(k-1)) (random search + local polish);
  3. multistart optimizer of the true gap DI at d = 4, 9 (lower-bound search; must not exceed).
Usage: python3 mi_square_exact.py [--quick]
"""
import sys
import numpy as np
from scipy.optimize import minimize

QUICK = "--quick" in sys.argv
rng = np.random.default_rng(20261207)


def xlx(x):
    x = np.asarray(x, float)
    o = np.zeros_like(x)
    m = x > 0
    o[m] = x[m] * np.log(x[m])
    return o


def H(v):
    return -xlx(v).sum()


def MI(Q):
    return H(Q.sum(1)) + H(Q.sum(0)) - H(Q.ravel())


def h(e):
    return H(np.array([e, 1 - e]))


def params(eps, k):
    kap = eps * k / (k - 1)
    lam = 2 * (1 - eps) - 2 * eps / (k - 1)
    lc = -2 - 2 * np.log(1 - eps)
    A = eps / (k * (k - 1))
    la = -1 - np.log(A)
    lb = np.log((k - 1) / (k * eps)) - 1
    return kap, lam, lc, la, A, lb


def psi(c, a, b, rho, eps, k):
    kap, lam, lc, la, A, lb = params(eps, k)
    t = c + b
    eta = lambda x: -x * np.log(x) if x > 0 else 0.0
    tl = 2 * t * np.log(rho) if t > 0 else 0.0
    return eta(c + a) + eta(t) + tl - kap * rho**2 - lam * rho - lc * c - la * a - lb * b


def chain(p, Q, eps, k):
    """Return (DI, J, cert) for P = diag(p), Q, with TV exactly delta <= eps (uses delta)."""
    d = len(p)
    qx, qy = Q.sum(1), Q.sum(0)
    diag = np.diag(Q).copy()
    c = np.minimum(p, diag)
    delta = 1 - c.sum()
    a, b = p - c, diag - c
    om = 1 - diag.sum()
    rho = np.sqrt(qx * qy)
    R = (rho**2).sum()
    DI = H(p) - MI(Q)
    L = xlx(diag).sum() - (diag[diag > 0] * np.log(qx[diag > 0] * qy[diag > 0])).sum()
    if om > 0:
        L += om * np.log(om / (1 - (qx * qy).sum()))
    J = H(p) - L
    kap, lam, lc, la, A, lb = params(delta, k)
    const = 2 * h(delta) + delta * np.log((k - 1) * (d - k) / k) - delta * k / (k - 1)
    cert = const + sum(psi(c[i], a[i], b[i], max(rho[i], 1e-300), delta, k) for i in range(d))
    target = 2 * h(eps) + 2 * eps * np.log(k - 1)
    return DI, J, cert, target


def random_pair(d, eps):
    """Random compressed pair with TV <= eps (decomposition c, a, B), mixed sparsity."""
    delta = eps * rng.random() ** 0.3
    u = rng.random(d) ** rng.choice([1, 4, 12])
    v = rng.random(d) ** rng.choice([1, 4, 12])
    w = rng.random((d, d)) ** rng.choice([1, 4, 12])
    if rng.random() < 0.3:
        u[rng.random(d) < 0.5] = 0
        u[rng.integers(d)] += 1
    u, v, w = u + 1e-12, v + 1e-12, w + 1e-12
    c = (1 - delta) * u / u.sum()
    a = delta * v / v.sum()
    B = delta * w / w.sum()
    p = c + a
    Q = np.diag(c) + B
    return p, Q, eps


def check_chain(trials):
    worst = [-np.inf] * 3
    for _ in range(trials):
        k = rng.choice([2, 3])
        d = k * k
        eps = (1 - 1 / k) * rng.random() ** 0.5
        eps = max(eps, 1e-4)
        p, Q, eps = random_pair(d, eps)
        DI, J, cert, tgt = chain(p, Q, eps, k)
        worst[0] = max(worst[0], DI - J)
        worst[1] = max(worst[1], J - cert)
        worst[2] = max(worst[2], cert - tgt)
    print(f"[chain] {trials} trials: max(DI-J)={worst[0]:.2e}  max(J-cert)={worst[1]:.2e}  "
          f"max(cert-target)={worst[2]:.2e}  (all must be <= ~1e-12)")


def check_nonsquare(trials):
    """Corollary: M_d <= 2h + 2 eps ln(k-1) - (k^2-d) eps/(k(k-1)) for d <= k^2; here d=3, k=2."""
    worst = -np.inf
    for _ in range(trials):
        eps = max(0.5 * rng.random() ** 0.5, 1e-4)
        p, Q, _ = random_pair(3, eps)
        DI = H(p) - MI(Q)
        worst = max(worst, DI - (2 * h(eps) - eps / 2))
    print(f"[d=3] {trials} trials: max(DI - (2h - eps/2)) = {worst:.2e} nats (must be <= 0)")


def check_letter(k, epss, starts):
    for eps in epss:
        best = -np.inf
        for _ in range(starts):
            x0 = rng.random(4) * np.array([1, eps, eps, 1])
            if rng.random() < 0.5:
                x0[rng.integers(1, 3)] = 0
            f = lambda x: -psi(abs(x[0]), abs(x[1]), abs(x[2]), abs(x[3]) + 1e-300, eps, k)
            r = minimize(f, x0, method="Nelder-Mead",
                         options={"xatol": 1e-12, "fatol": 1e-15, "maxiter": 3000})
            best = max(best, -r.fun)
        A = eps / (k * (k - 1))
        print(f"[letter] k={k} eps={eps:.3f}: sup psi - eps/(k(k-1)) = {best - A:+.2e}")


def gap(x, d, eps):
    u, v, w = x[:d], x[d:2 * d], x[2 * d:].reshape(d, d)
    c = (1 - eps) * u / u.sum()
    a = eps * v / v.sum()
    B = eps * w / w.sum()
    return H(c + a) - MI(np.diag(c) + B)


def optimize(d, k, eps, starts):
    n = 2 * d + d * d
    best = -np.inf
    for s in range(starts):
        if s % 2 == 0:
            kk = rng.integers(2, d)
            w = np.zeros((d, d))
            w[:kk, :kk] = 1 - np.eye(kk)
            x0 = np.r_[np.ones(kk), np.zeros(d - kk), np.zeros(kk), np.ones(d - kk), w.ravel()]
            x0 += rng.choice([0.01, 0.1, 0.5]) * rng.random(n)
        else:
            x0 = rng.random(n) ** rng.choice([1, 4, 10])
        r = minimize(lambda x: -gap(x, d, eps), x0, method="L-BFGS-B", bounds=[(0, None)] * n,
                     options={"maxiter": 4000, "ftol": 1e-15, "gtol": 1e-12})
        best = max(best, -r.fun)
    tgt = 2 * h(eps) + 2 * eps * np.log(k - 1)
    print(f"[opt] d={d} eps={eps:.3f}: best gap - (2h+2eps ln(k-1)) = {(best - tgt) / np.log(2):+.2e} bits")


if __name__ == "__main__":
    check_chain(2000 if QUICK else 40000)
    check_nonsquare(2000 if QUICK else 40000)
    check_letter(2, [0.05, 0.3, 0.5] if QUICK else [0.01, 0.1, 0.2, 0.3, 0.4, 0.45, 0.5], 200 if QUICK else 1500)
    check_letter(3, [0.1, 0.6] if QUICK else [0.05, 0.2, 0.4, 0.6, 2 / 3], 200 if QUICK else 1500)
    if not QUICK:
        for eps in [0.05, 0.2, 0.35, 0.5]:
            optimize(4, 2, eps, 40)
        for eps in [0.1, 0.4]:
            optimize(9, 3, eps, 12)
