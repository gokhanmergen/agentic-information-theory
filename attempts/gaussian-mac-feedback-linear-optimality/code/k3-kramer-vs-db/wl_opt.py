"""Widely-linear generalisation of Kramer's code (T = 2 real uses per step, real 2-dim
message point per user, arbitrary 2x2 A_j, C_j = I_2) plus rate splitting.
Kramer's code is the special case A_j = beta_j * Rot(psi_j).  Warm-started from the
Kramer+split optimum.  Every reported point is achievable (see lqg_opt.lqg_point)."""
import itertools
import numpy as np
from scipy.optimize import minimize
from lqg_opt import lqg_point
from split_opt import polymatroid_vertex, split_weighted

def Rot(t):
    return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])

def eval_wl(x, w, P, active, T=2):
    k = len(w); na = len(active); m = T
    As = [x[i * m * m:(i + 1) * m * m].reshape(m, m) for i in range(na)]
    q = P / (1 + np.exp(-np.clip(x[na * m * m:], -50, 50)))
    Nn = 1 + q.sum()
    rates = np.zeros(k); pk = np.zeros(k)
    if na:
        out = lqg_point(As, [np.eye(m)] * na)
        if out is None:
            return np.zeros(k), np.full(k, np.inf)
        rates[list(active)] = out[0]; pk[list(active)] = Nn * out[1]
    return rates + polymatroid_vertex(q, w), pk + q

def kramer_to_wl(active, xk, k):
    m = len(active)
    beta = 1 + np.exp(xk[:m]); psi = np.concatenate([[0.0], xk[m:2 * m - 1]])
    blocks = [(b * Rot(p)).ravel() for b, p in zip(beta, psi)]
    return np.concatenate(blocks + [xk[2 * m - 1:]])

def wl_weighted(P, w, nstart=30, seed=0, kramer_best=None):
    w = np.asarray(w, float); k = len(w); rng = np.random.default_rng(seed)
    if kramer_best is None:
        kramer_best = split_weighted(P, w, nstart=20, seed=seed)
    best = (kramer_best[0], kramer_best[1], ('kramer',) + tuple(kramer_best[2]))
    act0, xk = kramer_best[2]
    actives = [act0] + [c for c in itertools.combinations(range(k), 3) if c != tuple(act0)]
    for active in actives:
        if len(active) < 2:
            continue
        obj = lambda x: -float(w @ eval_wl(x, w, P, active)[0])
        cons = lambda x: np.clip((P - eval_wl(x, w, P, active)[1]) / P, -1e3, 1e3)
        starts = []
        if tuple(active) == tuple(act0):
            x0 = kramer_to_wl(active, xk, k)
            starts += [x0] + [x0 + rng.normal(0, 0.05, x0.size) for _ in range(nstart // 2)]
        for _ in range(nstart):
            blocks = [((1 + np.exp(rng.normal(np.log(0.3 * P + 0.05), 0.5))) * Rot(rng.uniform(0, 2 * np.pi))
                       + rng.normal(0, 0.2, (2, 2))).ravel() for _ in active]
            starts.append(np.concatenate(blocks + [rng.normal(-3, 2, k)]))
        for x0 in starts:
            try:
                r = minimize(obj, x0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': cons}],
                             options={'maxiter': 2000, 'ftol': 1e-15})
            except Exception:
                continue
            rates, pw = eval_wl(r.x, w, P, active)
            if np.all(pw <= P * (1 + 1e-9)) and w @ rates > best[0] + 1e-12:
                best = (float(w @ rates), rates, ('wl', active, r.x.copy()))
    return best

if __name__ == '__main__':
    import sys
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    v, rates, info = wl_weighted(P, w, nstart=int(sys.argv[3]) if len(sys.argv) > 3 else 20)
    print(P, w, v, rates, info[0])
