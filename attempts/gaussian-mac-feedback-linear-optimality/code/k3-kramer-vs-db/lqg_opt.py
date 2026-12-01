"""Stationary linear-feedback ("LQG"/generalised Kramer) codes with rate splitting.

User j has a message point s_j in R^m (m = M below), state recursion
    s_{i+1} = A (s_i - E[s_i | Y_i, past]),   X_{j,i} = c_j' s_{j,i},  c_j = e_1,
A = blockdiag(A_1..A_K) with all eigenvalues outside the unit circle.  The error
covariance converges to the stabilising DARE solution K*,
    K = A K A' - A K C'(N' + C K C')^{-1} C K A',   C = [c_1' ... c_K'],
and user j's message is decodable at any rate R_j < log2|det A_j| (rectangular
lattice in the real-Jordan coordinates of A_j; error covariance ~ A_j^{-n} K* A_j^{-n}').
Power of the feedback part: c_j' K*_jj c_j.  As in split_opt.py each user may add a
non-feedback Gaussian codeword (power q_j), decoded after the feedback part.
K* = L^{-1} with L the solution of the Stein equation L = A^{-T} L A^{-1} + A^{-T}C'C A^{-1}/N'.
"""
import itertools
import numpy as np
from scipy.linalg import solve_discrete_lyapunov, block_diag
from scipy.optimize import minimize
from split_opt import polymatroid_vertex

M = 2

def lqg_point(As, Cs=None, T=None):
    """Unit-noise rates/powers (per real use) of the stationary code with blocks As
    (m_j x m_j) and output maps Cs (T x m_j); default T = 1, C_j = e_1'.
    One 'step' uses the real channel T times.  Returns (rates, powers) or None."""
    m = [a.shape[0] for a in As]
    if Cs is None:
        T = 1
        Cs = [np.eye(1, mj) for mj in m]
    T = Cs[0].shape[0]
    A = block_diag(*As)
    ev = np.linalg.eigvals(A)
    if np.min(np.abs(ev)) <= 1.0 + 1e-6:
        return None
    Ci = np.hstack(Cs)
    Ainv = np.linalg.inv(A)
    try:
        L = solve_discrete_lyapunov(Ainv.T, Ainv.T @ Ci.T @ Ci @ Ainv)
        Kst = np.linalg.inv(0.5 * (L + L.T))
    except Exception:
        return None
    if not np.all(np.isfinite(Kst)):
        return None
    Kst = 0.5 * (Kst + Kst.T)
    if np.min(np.linalg.eigvalsh(Kst)) < -1e-9 * max(1, np.abs(Kst).max()):
        return None
    S = Ci @ Kst @ Ci.T
    G = A @ Kst @ Ci.T
    res = A @ Kst @ A.T - G @ np.linalg.solve(np.eye(T) + S, G.T) - Kst
    if np.abs(res).max() > 1e-7 * max(1, np.abs(Kst).max()):
        return None
    rates = []; powers = []; off = 0
    for a, c, mj in zip(As, Cs, m):
        rates.append(np.log2(abs(np.linalg.det(a))) / T)
        powers.append(np.trace(c @ Kst[off:off + mj, off:off + mj] @ c.T) / T); off += mj
    rates = np.array(rates)
    if abs(rates.sum() - 0.5 * np.log2(np.linalg.det(np.eye(T) + S)) / T) > 1e-6:
        return None
    return rates, np.array(powers)

def eval_lqg(x, w, P, active, m=M):
    k = len(w); na = len(active)
    As = [x[i * m * m:(i + 1) * m * m].reshape(m, m) for i in range(na)]
    q = P / (1 + np.exp(-np.clip(x[na * m * m:], -50, 50)))
    Nn = 1 + q.sum()
    rates = np.zeros(k); pk = np.zeros(k)
    if na:
        out = lqg_point(As)
        if out is None:
            return np.zeros(k), np.full(k, np.inf)
        rates[list(active)] = out[0]; pk[list(active)] = Nn * out[1]
    return rates + polymatroid_vertex(q, w), pk + q

def lqg_weighted(P, w, nstart=40, seed=0, m=M, x0s=(), actives=None):
    w = np.asarray(w, float); k = len(w); rng = np.random.default_rng(seed)
    best = (-np.inf, None, None)
    actives = actives or [c for r in (2, 3) for c in itertools.combinations(range(k), r)]
    for active in actives:
        na = len(active)
        obj = lambda x: -float(w @ eval_lqg(x, w, P, active, m)[0])
        cons = lambda x: np.clip((P - eval_lqg(x, w, P, active, m)[1]) / P, -1e3, 1e3)
        starts = [x for (act, x) in x0s if tuple(act) == tuple(active)]
        for s in range(nstart):
            blocks = []
            for i in range(na):
                b = 1 + np.exp(rng.normal(np.log(0.3 * P + 0.05), 0.7)); th = rng.uniform(0, np.pi)
                R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]) if m == 2 else np.eye(m)
                blk = b * R if m == 2 else b * np.eye(m)
                blocks.append((blk + rng.normal(0, 0.3, (m, m))).ravel())
            starts.append(np.concatenate(blocks + [rng.normal(-3, 2, k)]))
        for x0 in starts:
            try:
                r = minimize(obj, x0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': cons}],
                             options={'maxiter': 1500, 'ftol': 1e-14})
            except Exception:
                continue
            rates, pw = eval_lqg(r.x, w, P, active, m)
            if np.all(pw <= P * (1 + 1e-9)) and w @ rates > best[0]:
                best = (float(w @ rates), rates, (active, r.x.copy()))
    return best

if __name__ == '__main__':
    import sys
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    v, rates, info = lqg_weighted(P, w, nstart=int(sys.argv[3]) if len(sys.argv) > 3 else 30)
    print(P, w, v, rates, info[0])
