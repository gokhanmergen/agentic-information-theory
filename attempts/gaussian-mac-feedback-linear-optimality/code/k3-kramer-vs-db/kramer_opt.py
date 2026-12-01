"""Weighted sum-rate maximisation over Kramer's code (AWKJ 2012, Thm 2):
   maximise sum_j w_j log2|a_j|  s.t.  K*(a)_jj <= P,  |a_j| > 1, a_j distinct.
Multistart SLSQP.  Every returned point is an exactly achievable rate tuple
(rates log2|a_j| - eps, powers K*_jj recomputed in closed form)."""
import numpy as np
from scipy.optimize import minimize
from common import kramer_point

def _unpack(x, k):
    beta = 1.0 + np.exp(x[:k])
    psi = np.concatenate([[0.0], x[k:]])
    return beta * np.exp(1j * psi)

def kramer_weighted(P, w, nstart=60, seed=0, k=None):
    w = np.asarray(w, float); k = len(w) if k is None else k
    rng = np.random.default_rng(seed)
    best = (-np.inf, None)
    obj = lambda x: -float(w @ np.log2(np.abs(_unpack(x, k))))
    def cons(x):
        _, p, _ = kramer_point(_unpack(x, k))
        return (P - p) / P
    for s in range(nstart):
        x0 = np.concatenate([rng.normal(np.log(0.3 * P + 0.05), 1.0, k),
                             rng.uniform(0, 2 * np.pi, k - 1)])
        try:
            r = minimize(obj, x0, method='SLSQP',
                         constraints=[{'type': 'ineq', 'fun': cons}],
                         options={'maxiter': 500, 'ftol': 1e-13})
        except Exception:
            continue
        if not np.all(np.isfinite(r.x)):
            continue
        a = _unpack(r.x, k)
        rates, pw, _ = kramer_point(a)
        if np.all(pw <= P * (1 + 1e-9)) and -r.fun > best[0]:
            best = (-r.fun, a)
    return best

if __name__ == '__main__':
    from common import ozarow_weighted
    for P in [0.3, 1.0, 10.0]:
        for w in [(1, 0.2), (1, 0.5), (1, 0.8), (1, 1)]:
            v, a = kramer_weighted(P, w, nstart=30)
            print(f"K=2 P={P} w={w}: Kramer {v:.6f}  Ozarow {ozarow_weighted(P, *w):.6f}  rates {np.log2(np.abs(a))}")
