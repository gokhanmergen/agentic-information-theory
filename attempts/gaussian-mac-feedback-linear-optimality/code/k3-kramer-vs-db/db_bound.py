"""Weighted sum-rate of two outer regions, by column generation over input covariances.

CS  (cut-set, rigorous outer bound on C_FB):
      union over Q >= 0, Q_jj <= P, of {R >= 0 : R_S <= f_S(Q) for all S}.
DBG (Gaussian dependence-balance region with time sharing; a rigorous outer bound
     on the LINEAR-feedback region C_LF, see Claim 1 of the attempt file):
      union over finite mixtures {(p_t, Q_t)} with sum_t p_t Q_t,jj <= P and
      sum_t p_t g_pi(Q_t) >= 0 for every partition pi, of
      {R >= 0 : R_S <= sum_t p_t f_S(Q_t)}.
Primal: LP over a growing pool of columns Q_t  -> lower bound LB on the value.
Dual  : with LP duals (y, gamma, nu), UB = max_Q [y.f(Q) + gamma.g(Q) - nu.diag Q] + nu.P.
The inner max over Q is a 6-parameter non-convex problem solved by multistart
L-BFGS, so UB is a numerical (not certified) upper bound.
"""
import sys, json
import numpy as np
from scipy.optimize import linprog, minimize
from common import SUBSETS, PARTITIONS, fvec, db_slacks

def Q_of(x):
    L = np.zeros((3, 3)); L[np.tril_indices(3)] = x
    return L @ L.T

def column(Q):
    f = fvec(Q)
    col = (np.array([f[S] for S in SUBSETS]), db_slacks(f), np.diag(Q).copy())
    if not all(np.all(np.isfinite(c)) for c in col):
        return None
    return col

def solve_lp(cols, w, P, use_db):
    T = len(cols); nS = len(SUBSETS)
    c = np.concatenate([-np.asarray(w, float), np.zeros(T)])
    A = []; b = []
    for si, S in enumerate(SUBSETS):
        row = np.zeros(3 + T); row[list(S)] = 1.0
        row[3:] = [-col[0][si] for col in cols]; A.append(row); b.append(0.0)
    if use_db:
        for pi in range(len(PARTITIONS)):
            row = np.zeros(3 + T); row[3:] = [-col[1][pi] for col in cols]; A.append(row); b.append(0.0)
    for j in range(3):
        row = np.zeros(3 + T); row[3:] = [col[2][j] for col in cols]; A.append(row); b.append(P)
    Aeq = np.zeros((1, 3 + T)); Aeq[0, 3:] = 1.0
    for method in ('highs', 'highs-ds', 'highs-ipm'):
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), A_eq=Aeq, b_eq=[1.0],
                      bounds=[(0, None)] * (3 + T), method=method)
        if res.status == 0 and res.ineqlin.marginals is not None:
            break
    else:
        raise RuntimeError('LP failed: ' + str(res.message))
    lam = -res.ineqlin.marginals
    y = lam[:nS]
    gam = lam[nS:nS + len(PARTITIONS)] if use_db else np.zeros(len(PARTITIONS))
    nu = lam[-3:]
    mu = -res.eqlin.marginals[0]
    return -res.fun, res.x, y, gam, nu, mu

def lagr(x, y, gam, nu):
    Q = Q_of(x); fv, g, d = column(Q)
    return float(y @ fv + gam @ g - nu @ d)

def inner_max(y, gam, nu, P, rng, nstart, pool):
    best = (-np.inf, None); found = []
    starts = [rng.normal(0, np.sqrt(P), 6) for _ in range(nstart)] + [p + rng.normal(0, 0.05 * np.sqrt(P), 6) for p in pool]
    for x0 in starts:
        r = minimize(lambda x: -lagr(x, y, gam, nu), x0, method='L-BFGS-B', options={'maxiter': 400})
        found.append((-r.fun, r.x))
        if -r.fun > best[0]:
            best = (-r.fun, r.x)
    found.sort(key=lambda t: -t[0])
    return best, [f[1] for f in found[:5]]

def bound(P, w, use_db=True, iters=60, nstart=24, seed=1, tol=1e-6, verbose=False):
    rng = np.random.default_rng(seed)
    xs = [np.array([np.sqrt(P), 0, np.sqrt(P), 0, 0, np.sqrt(P)])]
    xs += [rng.normal(0, np.sqrt(P), 6) for _ in range(20)]
    xs = [x for x in xs if column(Q_of(x)) is not None]
    cols = [column(Q_of(x)) for x in xs]
    pool = []
    LB = UB = None
    for it in range(iters):
        LB, sol, y, gam, nu, mu = solve_lp(cols, w, P, use_db)
        (vmax, xbest), top = inner_max(y, gam, nu, P, rng, nstart, pool)
        UB = vmax + nu @ np.full(3, P)
        if verbose:
            print(f"  it {it}: LB {LB:.7f} UB {UB:.7f} cols {len(cols)}", flush=True)
        if UB - LB < tol:
            break
        for x in top:
            col = column(Q_of(x))
            if col is not None and np.max(np.diag(Q_of(x))) < 50 * P:
                xs.append(x); cols.append(col)
        pool = top[:3]
    # report the active mixture
    p = sol[3:]; T = len(p)
    mix = [(float(p[t]), Q_of(xs[t]).round(5).tolist()) for t in range(T) if p[t] > 1e-6]
    return LB, UB, sol[:3], mix

if __name__ == '__main__':
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    use_db = (sys.argv[3] == 'db') if len(sys.argv) > 3 else True
    LB, UB, R, mix = bound(P, w, use_db, verbose=True)
    print(json.dumps({'P': P, 'w': w, 'db': use_db, 'LB': LB, 'UB': UB, 'R': R.tolist(), 'mix': mix}))
