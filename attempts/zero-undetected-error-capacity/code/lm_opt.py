"""Heuristic outer maximisation of the k-letter LM rate over P (softmax + L-BFGS,
gradient from the envelope theorem on the Sinkhorn dual).  The optimiser is NOT
part of any certificate: the certificate (certify.py) re-evaluates the final P
rigorously."""
import numpy as np
from scipy.optimize import minimize


def dense(rows, ny):
    nx = len(rows)
    Wd = np.zeros((nx, ny))
    for x, r in enumerate(rows):
        for y, w in r.items():
            Wd[x, y] = float(w)
    return Wd


def lm_value_grad(P, Wd, iters=5000, tol=1e-12):
    K = (Wd > 0).astype(float)
    R = P @ Wd
    xs = P > 1e-300
    ys = R > 1e-300
    Ks = K[np.ix_(xs, ys)]
    p, r = P[xs], R[ys]
    u = np.ones(xs.sum()); v = np.ones(ys.sum())
    for _ in range(iters):
        u = p / (Ks @ v)
        v2 = r / (Ks.T @ u)
        if np.max(np.abs(v2 - v) / v2) < tol:
            v = v2; break
        v = v2
    u = p / (Ks @ v)
    Q = u[:, None] * Ks * v[None, :]
    m = Q > 0
    val = np.sum(Q[m] * np.log(Q[m])) - np.sum(p * np.log(p)) - np.sum(r * np.log(r))
    alpha = np.full(len(P), -50.0); beta = np.zeros(Wd.shape[1])
    alpha[xs] = np.log(u) + 1; beta[ys] = np.log(v)
    logR = np.zeros_like(R); logR[ys] = np.log(r)
    logP = np.zeros_like(P); logP[xs] = np.log(p)
    g = alpha + Wd @ beta - logP - 1 - Wd @ (logR + 1)
    return val, g


def optimise(Wd, k, restarts=20, seed=0, init=None, maxiter=500):
    rng = np.random.default_rng(seed)
    nx = Wd.shape[0]
    best = (-1, None)

    def obj(z):
        if not np.all(np.isfinite(z)):
            return 0.0, np.zeros_like(z)
        z = np.clip(z - z.max(), -600, 0)
        P = np.exp(z); P /= P.sum()
        P = np.maximum(P, 1e-300)
        try:
            v, g = lm_value_grad(P, Wd)
        except (ValueError, FloatingPointError):
            return 0.0, np.zeros_like(z)
        if not (np.isfinite(v) and np.all(np.isfinite(g))):
            return 0.0, np.zeros_like(z)
        gz = P * (g - P @ g)
        return -v, -gz

    if init is None:
        starts = []
    else:
        starts = [np.log(np.maximum(P0, 1e-12)) + 0.01 * rng.normal(size=nx) * j
                  for P0 in init for j in range(3)]
    starts += [rng.normal(size=nx) * s for s in np.linspace(0.5, 6, restarts)]
    for z0 in starts:
        res = minimize(obj, z0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter})
        if -res.fun > best[0] and np.all(np.isfinite(res.x)):
            z = res.x - res.x.max(); P = np.exp(z); P /= P.sum()
            best = (-res.fun, P)
    return best[0] / k / np.log(2), best[1]
