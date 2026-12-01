"""Kramer's code + rate splitting (superposition of a non-feedback Gaussian codeword).

User j splits power P = p_j + q_j.  The Kramer part (message point, AWKJ Thm 2
with A = diag(a)) runs over an effective white noise of variance 1 + sum_k q_k
(the codewords V_k are i.i.d. Gaussian, independent of everything; AWKJ's error
analysis uses only second moments).  After the Kramer message points are decoded
the receiver rebuilds and subtracts the Kramer signals and decodes the V's with
the no-feedback MAC polymatroid C(sum_{S} q / 1).  Weighted sum-rate of the
polymatroid is attained at a greedy vertex.

Rates (bits/real use): R_j = log2|a_j| + R^V_j.  Powers: N' K*(a)_jj + q_j <= P,
where K*(a) is the unit-noise DARE solution (powers scale with the noise level).
"""
import itertools
import numpy as np
from scipy.optimize import minimize
from common import kramer_point, C

def polymatroid_vertex(q, w):
    """max w.R over {R_S <= C(sum_S q)}: greedy in order of decreasing weight."""
    k = len(q); order = np.argsort(-np.asarray(w)); R = np.zeros(k)
    # decode lowest-weight user first: highest weight user sees no interference
    used = []
    for j in order:
        prev = C(sum(q[i] for i in used))
        used.append(j)
        R[j] = C(sum(q[i] for i in used)) - prev
    return R

def eval_split(x, w, P, active):
    """x = [log(beta-1) for active users, phases (len(active)-1), logit split for all users]"""
    k = len(w); m = len(active)
    s = 1 / (1 + np.exp(-x[m + max(m - 1, 0):]))       # fraction of power to the codeword
    q = s * P
    Nn = 1.0 + q.sum()
    rates = np.zeros(k); pk = np.zeros(k)
    if m > 0:
        beta = 1 + np.exp(x[:m]); psi = np.concatenate([[0.0], x[m:m + m - 1]])
        a = beta * np.exp(1j * psi)
        r, p, _ = kramer_point(a)
        rates[list(active)] = r; pk[list(active)] = Nn * p
    rates = rates + polymatroid_vertex(q, w)
    return rates, pk + q

def split_weighted(P, w, nstart=40, seed=0):
    w = np.asarray(w, float); k = len(w); rng = np.random.default_rng(seed)
    best = (-np.inf, None, None)
    for m in range(0, k + 1):
        for active in itertools.combinations(range(k), m):
            if m == 1:      # single-user feedback gives nothing over a codeword
                continue
            dim = m + max(m - 1, 0) + k
            obj = lambda x: -float(w @ eval_split(x, w, P, active)[0])
            cons = lambda x: (P - eval_split(x, w, P, active)[1]) / P
            for s in range(nstart if m > 0 else 3):
                x0 = np.concatenate([rng.normal(np.log(0.3 * P + 0.05), 1.0, m),
                                     rng.uniform(0, 2 * np.pi, max(m - 1, 0)),
                                     rng.normal(0, 2, k)])
                try:
                    r = minimize(obj, x0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': cons}],
                                 options={'maxiter': 800, 'ftol': 1e-14})
                except Exception:
                    continue
                if not np.all(np.isfinite(r.x)):
                    continue
                rates, pw = eval_split(r.x, w, P, active)
                if np.all(pw <= P * (1 + 1e-9)) and w @ rates > best[0]:
                    best = (float(w @ rates), rates, (active, r.x.copy()))
    return best

if __name__ == '__main__':
    from common import ozarow_weighted
    for P in [1.0, 10.0]:
        for w in [(1, 0.2), (1, 0.5), (1, 0.8)]:
            v, rates, _ = split_weighted(P, w, nstart=20)
            print(f"K=2 P={P} w={w}: Kramer+split {v:.6f}  Ozarow {ozarow_weighted(P, *w):.6f} rates {rates}")
