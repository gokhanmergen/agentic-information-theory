"""Asymptotic constants of pure Subset Selection layers vs. layer mixtures.

C(Q) = lim sqrt(n) * (minimax KL risk with channel Q), in nats, is (Claims 1-3 of the attempt)
the boundary sup of the local values; for S_k-symmetric channels at a vertex this is
      C_vertex(Q) = sqrt(diag) * W_{k-1}(rho),     (diag, rho) of (M_{e_j}^{-1})_{ZZ}.
W_d is interpolated (cubic spline in rho) from the tables produced by wfunc.py.

usage: python3 compare.py k Wtable.json [E_min E_max nE]
Prints, for each E on the grid: C_s for every layer s, the best mixture of layers
(optimised over the simplex of layer weights, vertex value only), and the relative gain
      gain = 1 - C_mix / min_s C_s.
"""
import sys, json
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize
from channels import layer_weights, vertex_cov, exch_params


def load_W(path):
    res = json.load(open(path))
    rho = np.array([r['rho'] for r in res]); B = np.array([r['B'] for r in res])
    o = np.argsort(rho)
    return CubicSpline(rho[o], B[o]), (rho.min(), rho.max())


def vertex_const(k, E, lam, W, rng):
    S = vertex_cov(k, E, layer_weights(k, E, lam))
    dg, rho = exch_params(S)
    if not (rng[0] - 1e-9 <= rho <= rng[1] + 1e-9):
        raise ValueError('rho %.4f outside table %s' % (rho, rng))
    return np.sqrt(dg) * float(W(rho)), dg, rho


def best_mixture(k, E, W, rng, starts=None):
    ss = list(range(1, k))

    def f(th):
        p = np.exp(th - th.max()); p /= p.sum()
        return vertex_const(k, E, dict(zip(ss, p)), W, rng)[0]

    best = (np.inf, None)
    if starts is None:
        starts = [np.zeros(k - 1)] + [np.eye(k - 1)[i] * 3 for i in range(k - 1)]
        starts += [np.log(np.eye(k - 1)[i] + np.eye(k - 1)[j] + 1e-3)
                   for i in range(k - 1) for j in range(i + 1, k - 1)]
    for th0 in starts:
        r = minimize(f, th0, method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13, maxiter=20000))
        if r.fun < best[0]:
            p = np.exp(r.x - r.x.max()); p /= p.sum()
            best = (r.fun, p)
    return best


if __name__ == '__main__':
    k = int(sys.argv[1]); W, rng = load_W(sys.argv[2])
    Emin, Emax, nE = (float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 \
        else (1.1, 8.0, 40)
    for E in np.geomspace(Emin, Emax, nE):
        Cs = [vertex_const(k, E, {s: 1.0}, W, rng)[0] for s in range(1, k)]
        Cm, lam = best_mixture(k, E, W, rng)
        sbest = int(np.argmin(Cs)) + 1
        print('k=%d E=%.4f eps=%.4f  C_s=%s  best s=%d  C_mix=%.6f lam=%s  gain=%.4f%%' % (
            k, E, np.log(E), np.round(Cs, 5), sbest, Cm, np.round(lam, 3),
            100 * (1 - Cm / min(Cs))), flush=True)
