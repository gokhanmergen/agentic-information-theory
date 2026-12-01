"""Multi-mode Kramer codes (complex form, i.e. T = 2 real uses per step), plus rate splitting.

Every diagonalisable stationary linear-feedback code with Kalman-gain correction
reduces, in scaled modal coordinates eta_p, to: modes lambda_p (|lambda_p| > 1, distinct),
each owned by one user; Cov(eta) = M^{-1}, M_pq = 1/(conj(lambda_p) lambda_q - 1)
(independent of the output weights).  User j: rate sum_{p in j} log2|lambda_p|
(bits per real use), power 1_j' M^{-1} 1_j.  One mode per user = Kramer (AWKJ Thm 2)."""
import numpy as np
from scipy.optimize import minimize
from split_opt import polymatroid_vertex

def mm_point(lams, owner, k):
    lams = np.asarray(lams, complex)
    if np.any(np.abs(lams) <= 1 + 1e-9) or not np.all(np.isfinite(lams)):
        return None
    M = 1.0 / (np.conj(lams)[:, None] * lams[None, :] - 1.0)
    try:
        Kc = np.linalg.inv(M)
    except np.linalg.LinAlgError:
        return None
    Kc = 0.5 * (Kc + Kc.conj().T)
    if not np.all(np.isfinite(Kc)) or np.min(np.linalg.eigvalsh(Kc)) < -1e-9 * max(1, np.abs(Kc).max()):
        return None
    rates = np.zeros(k); pw = np.zeros(k)
    for j in range(k):
        idx = np.where(owner == j)[0]
        rates[j] = np.log2(np.abs(lams[idx])).sum()
        pw[j] = np.real(Kc[np.ix_(idx, idx)].sum())
    tot = 0.5 * np.log2(1 + np.real(Kc.sum()))
    if abs(rates.sum() - tot) > 1e-6:
        return None
    return rates, pw

def eval_mm(x, w, P, owner):
    k = len(w); nm = len(owner)
    lam = (1 + np.exp(x[:nm])) * np.exp(1j * np.concatenate([[0.0], x[nm:2 * nm - 1]]))
    q = P / (1 + np.exp(-np.clip(x[2 * nm - 1:], -50, 50)))
    Nn = 1 + q.sum()
    out = mm_point(lam, owner, k)
    if out is None:
        return np.zeros(k), np.full(k, np.inf)
    return out[0] + polymatroid_vertex(q, w), Nn * out[1] + q

def mm_weighted(P, w, modes_per_user=(2, 2, 2), nstart=30, seed=0):
    w = np.asarray(w, float); k = len(w); rng = np.random.default_rng(seed)
    owner = np.concatenate([[j] * m for j, m in enumerate(modes_per_user)])
    nm = len(owner)
    obj = lambda x: -float(w @ eval_mm(x, w, P, owner)[0])
    cons = lambda x: np.clip((P - eval_mm(x, w, P, owner)[1]) / P, -1e3, 1e3)
    best = (-np.inf, None, None)
    for s in range(nstart):
        x0 = np.concatenate([rng.normal(np.log(0.15 * P + 0.02), 1.0, nm), rng.uniform(0, 2 * np.pi, nm - 1),
                             rng.normal(-3, 2, k)])
        try:
            r = minimize(obj, x0, method='SLSQP', constraints=[{'type': 'ineq', 'fun': cons}],
                         options={'maxiter': 3000, 'ftol': 1e-15})
        except Exception:
            continue
        rates, pw = eval_mm(r.x, w, P, owner)
        if np.all(pw <= P * (1 + 1e-9)) and w @ rates > best[0]:
            best = (float(w @ rates), rates, r.x.copy())
    return best

if __name__ == '__main__':
    import sys
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    mpu = tuple(int(v) for v in sys.argv[3].split(',')) if len(sys.argv) > 3 else (2, 2, 2)
    v, r, x = mm_weighted(P, w, mpu, nstart=int(sys.argv[4]) if len(sys.argv) > 4 else 30)
    print(P, w, mpu, v, r)
