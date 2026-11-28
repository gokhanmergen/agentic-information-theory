"""Check that the vertices dominate the boundary sup for symmetric (layer-mixture) channels.

For a channel symmetric under S_k, a boundary point P0 with support size r and zero set Z
(|Z| = d = k - r) has an exchangeable local covariance Sigma_ZZ = diag * R_rho, and the local
value is sqrt(diag) * W_d(rho).  Using only the crude bounds
      d V1 sqrt(1 + (d-1) rho_-)  <=  W_d(rho)  <=  d V1          (rho <= 0 case;
      for rho > 0 the upper bound d V1 still holds: coordinatewise estimation),
a face is dominated by the vertex as soon as
      max_{P0 in face} (k-r) sqrt(diag(P0))  <  (k-1) sqrt(diag_v (1 + (k-2) rho_v)).
We maximise over P0 in the relative interior of the face by random search + Nelder-Mead on
softmax coordinates.

usage: python3 faces.py k E lam_s1,lam_s2,...   (layer weights for s = 1..k-1)
"""
import sys
import numpy as np
from scipy.optimize import minimize
from channels import layer_weights, local_cov, vertex_cov, exch_params

V1 = 0.378974886   # W_1 lower bound, v1_mpmath.py (25-digit Bayes risk of a 5-atom prior)


def face_value_upper(k, E, mus, r, rng, ntry=200):
    """max over P0 with support {0..r-1} of (k-r) sqrt(diag(Sigma_ZZ(P0))) (crude W upper bound)."""
    Z = list(range(r, k))
    d = k - r

    def f(th):
        p = np.exp(th - th.max()); p /= p.sum()
        P0 = np.zeros(k); P0[:r] = p
        S = local_cov(k, E, mus, P0, Z)
        dg, rho = exch_params(S)
        return -d * np.sqrt(dg), rho

    best, brho, bP = -np.inf, None, None
    for _ in range(ntry):
        th = rng.normal(size=r) * 2
        v, rho = f(th)
        if -v > best:
            best, brho, bP = -v, rho, th
    if r > 1:
        res = minimize(lambda t: f(t)[0], bP, method='Nelder-Mead',
                       options=dict(xatol=1e-8, fatol=1e-12, maxiter=4000))
        if -res.fun > best:
            best, bP = -res.fun, res.x
            brho = f(bP)[1]
    p = np.exp(bP - bP.max()); p /= p.sum()
    return best, brho, p


def report(k, E, lam):
    mus = layer_weights(k, E, lam)
    Sv = vertex_cov(k, E, mus)
    dg, rho = exch_params(Sv)
    d = k - 1
    lo = d * np.sqrt(dg * (1 + (d - 1) * min(rho, 0.0)))
    hi = d * np.sqrt(dg)
    rng = np.random.default_rng(0)
    rows = []
    for r in range(2, k):
        fv, frho, p = face_value_upper(k, E, mus, r, rng)
        rows.append((r, fv, frho, p))
    return (dg, rho, lo, hi), rows


def face_value_W(k, E, mus, r, Wd, rng, ntry=200, seed=0):
    """max over P0 with support {0..r-1} of sqrt(diag) * W_d(rho), d = k - r, using an
    interpolated table Wd (callable on [rng[0], rng[1]]); for d = 1, W_1 = V1."""
    Z = list(range(r, k)); d = k - r
    rs = np.random.default_rng(seed)

    def f(th):
        p = np.exp(th - th.max()); p /= p.sum()
        P0 = np.zeros(k); P0[:r] = p
        dg, rho = exch_params(local_cov(k, E, mus, P0, Z))
        if d == 1:
            return -np.sqrt(dg) * V1
        if Wd is None or not (rng[0] - 1e-9 <= rho <= rng[1] + 1e-9):
            return -np.sqrt(dg) * d * V1        # conservative: W_d(rho) <= d V1 (Claim 5)
        return -np.sqrt(dg) * float(Wd(rho))

    ths = [rs.normal(size=r) * 2 for _ in range(ntry)] + [np.zeros(r)]
    vals = [f(t) for t in ths]
    th0 = ths[int(np.argmin(vals))]
    res = minimize(f, th0, method='Nelder-Mead', options=dict(xatol=1e-8, fatol=1e-12, maxiter=4000))
    p = np.exp(res.x - res.x.max()); p /= p.sum()
    return -res.fun, p


if __name__ == '__main__':
    k = int(sys.argv[1]); E = float(sys.argv[2])
    lam = {s + 1: float(x) for s, x in enumerate(sys.argv[3].split(','))}
    (dg, rho, lo, hi), rows = report(k, E, lam)
    print('vertex: diag=%.6f rho=%.6f  value/V1 in [%.5f, %.5f]' % (dg, rho, lo, hi))
    for r, fv, frho, p in rows:
        print('  support size r=%d: max (k-r) sqrt(diag) = %.5f (rho=%.4f, P0=%s)  dominated=%s'
              % (r, fv, frho, np.round(p, 4), fv < lo))
