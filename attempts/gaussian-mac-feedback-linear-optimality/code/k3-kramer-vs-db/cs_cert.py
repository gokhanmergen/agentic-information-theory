"""Cut-set bound in direction w with a dual certificate.

V_CS(w) = max_{Q >= 0, Q_jj <= P} max {w.R : R >= 0, R_S <= f_S(Q)}.
Weak duality: for every y >= 0 with sum_{S ni j} y_S >= w_j,
     V_CS(w) <= max_{Q >= 0, diag Q <= P} g_y(Q),   g_y(Q) = sum_S y_S f_S(Q),
and g_y is concave (Schur complements are matrix-concave, log(1+.) concave increasing).
Tangent bound at Q0:  g_y(Q) <= g_y(Q0) + <G, Q - Q0>,  G = grad g_y(Q0), and
     max {<G,Q> : Q >= 0, Q_jj <= P} <= P * sum(nu)  whenever nu >= 0, Diag(nu) - G >= 0.
So  UB = g_y(Q0) - <G,Q0> + P*sum(nu)  is a valid upper bound for ANY Q0 > 0, any feasible y.
(Floating-point evaluation; not interval arithmetic.)"""
import numpy as np
from scipy.optimize import minimize, linprog
from common import SUBSETS, fvec

def Q_of(x):
    L = np.zeros((3, 3)); L[np.tril_indices(3)] = x
    return L @ L.T

def lp_at(Q, w):
    f = fvec(Q); fv = np.array([f[S] for S in SUBSETS])
    A = np.array([[1.0 if j in S else 0.0 for j in range(3)] for S in SUBSETS])
    res = linprog(-np.asarray(w, float), A_ub=A, b_ub=fv, bounds=[(0, None)] * 3, method='highs')
    return -res.fun, res.x, -res.ineqlin.marginals

def gfun(Q, y):
    f = fvec(Q)
    return float(sum(y[i] * f[S] for i, S in enumerate(SUBSETS)))

def grad(Q, y, h=1e-7):
    G = np.zeros((3, 3))
    for a in range(3):
        for b in range(a, 3):
            E = np.zeros((3, 3)); E[a, b] = E[b, a] = 1.0
            d = (gfun(Q + h * E, y) - gfun(Q - h * E, y)) / (2 * h)
            if a == b:
                G[a, a] = d
            else:
                G[a, b] = G[b, a] = d / 2
    return G

def best_nu(G):
    # minimise sum(nu) s.t. Diag(nu) - G >= 0, nu >= 0 (3 variables)
    nu0 = np.maximum(np.diag(G) + np.abs(G).sum(1) - np.abs(np.diag(G)), 0) + 1e-12
    cons = [{'type': 'ineq', 'fun': lambda nu: np.linalg.eigvalsh(np.diag(nu) - G)[0]}]
    r = minimize(lambda nu: nu.sum(), nu0, method='SLSQP', bounds=[(0, None)] * 3, constraints=cons,
                 options={'ftol': 1e-15, 'maxiter': 500})
    nu = np.maximum(r.x, 0)
    # repair to strict PSD with a tiny shift
    shift = max(0.0, -np.linalg.eigvalsh(np.diag(nu) - G)[0]) + 1e-13
    nu = nu + shift
    np.linalg.cholesky(np.diag(nu) - G)  # raises if not PSD
    return nu

def cs_bound(P, w, nstart=6, seed=0):
    rng = np.random.default_rng(seed); w = np.asarray(w, float)
    best = (-np.inf, None)
    def fv(x):
        f = fvec(Q_of(x)); return np.array([f[S] for S in SUBSETS])
    A = np.array([[1.0 if j in S else 0.0 for j in range(3)] for S in SUBSETS])
    for s in range(nstart):
        x0 = np.concatenate([np.full(3, 0.05), rng.normal(0, np.sqrt(P / 2), 6)])
        cons = [{'type': 'ineq', 'fun': lambda z: fv(z[3:]) - A @ z[:3]},
                {'type': 'ineq', 'fun': lambda z: (P - np.diag(Q_of(z[3:]))) / P}]
        r = minimize(lambda z: -w @ z[:3], x0, method='SLSQP', constraints=cons,
                     bounds=[(0, None)] * 3 + [(None, None)] * 6, options={'maxiter': 2000, 'ftol': 1e-15})
        Q = Q_of(r.x[3:])
        Q = Q * np.minimum(1.0, P / np.maximum(np.diag(Q), 1e-300))[:, None] ** 0  # unchanged; feasibility checked below
        d = np.sqrt(np.minimum(1.0, P / np.diag(Q))); Q = Q * np.outer(d, d)   # enforce diag <= P exactly
        v = lp_at(Q, w)[0]
        if v > best[0]:
            best = (v, Q)
    LB, Q0 = best
    _, R, y = lp_at(Q0, w)
    # maximise the concave g_y over {Q >= 0, diag <= P} starting from Q0 (better tangent point)
    L0 = np.linalg.cholesky(Q0 + 1e-10 * np.eye(3))[np.tril_indices(3)]
    r = minimize(lambda x: -gfun(Q_of(x), y), L0, method='SLSQP',
                 constraints=[{'type': 'ineq', 'fun': lambda x: (P - np.diag(Q_of(x))) / P}],
                 options={'maxiter': 2000, 'ftol': 1e-15})
    Q1 = Q_of(r.x) + 1e-10 * np.eye(3)
    G = grad(Q1, y); nu = best_nu(G)
    UB = gfun(Q1, y) - float(np.sum(G * Q1)) + P * nu.sum()
    return {'LB': LB, 'UB': UB, 'R': R.tolist(), 'Q': Q0.tolist(), 'y': y.tolist(), 'nu': nu.tolist()}

def maxg(y, P, x0):
    r = minimize(lambda x: -gfun(Q_of(x), y), x0, method='SLSQP',
                 constraints=[{'type': 'ineq', 'fun': lambda x: (P - np.diag(Q_of(x))) / P}],
                 options={'maxiter': 2000, 'ftol': 1e-15})
    Q = Q_of(r.x); d = np.sqrt(np.minimum(1.0, P / np.diag(Q))); Q = Q * np.outer(d, d)
    return gfun(Q, y), Q, r.x

def certify(y, Q, P):
    Q1 = Q + 1e-10 * np.eye(3)
    G = grad(Q1, y); nu = best_nu(G)
    return gfun(Q1, y) - float(np.sum(G * Q1)) + P * nu.sum()

def cs_certified(P, w, iters=200, tol=1e-9, seed=0):
    """Kelley cutting planes on the convex dual  min_{y in Y_w} max_Q g_y(Q)."""
    w = np.asarray(w, float); rng = np.random.default_rng(seed)
    first = cs_bound(P, w, nstart=4, seed=seed)
    pool = [np.array(first['Q'])]
    A = np.array([[1.0 if j in S else 0.0 for j in range(3)] for S in SUBSETS])  # 7x3
    nS = len(SUBSETS); best_ub = np.inf; best = None
    xprev = np.linalg.cholesky(pool[0] + 1e-9 * np.eye(3))[np.tril_indices(3)]
    for it in range(iters):
        F = np.array([[fvec(Q)[S] for S in SUBSETS] for Q in pool])
        # variables (y_1..y_7, t): min t ; F y - t <= 0 ; -A' y <= -w ; y >= 0
        c = np.zeros(nS + 1); c[-1] = 1
        Aub = np.vstack([np.hstack([F, -np.ones((len(pool), 1))]), np.hstack([-A.T, np.zeros((3, 1))])])
        bub = np.concatenate([np.zeros(len(pool)), -w])
        res = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(0, None)] * nS + [(None, None)], method='highs')
        y, t = res.x[:nS], res.x[-1]
        v, Q, xprev = maxg(y, P, xprev)
        for _ in range(2):
            v2, Q2, x2 = maxg(y, P, rng.normal(0, np.sqrt(P / 2), 6))
            if v2 > v: v, Q, xprev = v2, Q2, x2
        if v < best_ub:
            best_ub, best = v, (y.copy(), Q.copy())
        if v - t < tol:
            break
        pool.append(Q)
    y, Q = best
    UB = certify(y, Q, P)
    return {'LB': first['LB'], 'UB_numeric': best_ub, 'UB_cert': UB, 'R': first['R'], 'Q': first['Q'],
            'y': y.tolist(), 'iters': it + 1}

def kkt_y(P, w, Q, R, act_tol=1e-7):
    """Multipliers y from KKT at the primal optimum: sum_S y_S grad f_S(Q) = Diag(nu),
    sum_{S ni j} y_S = w_j (j with R_j > 0), y_S = 0 for inactive S, y, nu >= 0 (NNLS)."""
    from scipy.optimize import nnls
    w = np.asarray(w, float); f = fvec(Q)
    act = [i for i, S in enumerate(SUBSETS) if f[S] - sum(R[j] for j in S) < act_tol]
    grads = []
    for i in act:
        e = np.zeros(len(SUBSETS)); e[i] = 1.0; grads.append(grad(Q, e))
    iu = np.triu_indices(3)
    rows = []; rhs = []
    scale = 10.0
    # gradient equations (6) with unknown nu_j on the diagonal entries where diag is at P
    tight = [j for j in range(3) if Q[j, j] > P * (1 - 1e-9)]
    for (a, b) in zip(*iu):
        row = [g[a, b] for g in grads] + [(-1.0 if (a == b and a in tight) else 0.0) for a_ in [a] for j in tight if True][:0]
        row = [g[a, b] for g in grads] + [(-1.0 if (a == b and a == j) else 0.0) for j in tight]
        rows.append(row); rhs.append(0.0)
    for j in range(3):
        if R[j] > 1e-9:
            rows.append([scale * (1.0 if j in SUBSETS[i] else 0.0) for i in act] + [0.0] * len(tight)); rhs.append(scale * w[j])
    sol, resid = nnls(np.array(rows), np.array(rhs))
    y = np.zeros(len(SUBSETS)); y[act] = sol[:len(act)]
    # make y dual-feasible for the R-LP: sum_{S ni j} y_S >= w_j
    A = np.array([[1.0 if j in S else 0.0 for j in range(3)] for S in SUBSETS])
    deficit = np.maximum(w - A.T @ y, 0)
    y[[SUBSETS.index((j,)) for j in range(3)]] += deficit
    return y, resid

def cs_fast(P, w, seed=0):
    first = cs_bound(P, w, nstart=4, seed=seed)
    Q = np.array(first['Q']); R = np.array(first['R'])
    y, resid = kkt_y(P, w, Q, R)
    best = None
    for Qt in [Q, maxg(y, P, np.linalg.cholesky(Q + 1e-9 * np.eye(3))[np.tril_indices(3)])[1]]:
        ub = certify(y, Qt, P)
        best = ub if best is None else min(best, ub)
    return {'LB': first['LB'], 'UB_cert': best, 'R': first['R'], 'Q': first['Q'], 'y': y.tolist(), 'kkt_resid': resid}

if __name__ == '__main__':
    import sys, json
    P = float(sys.argv[1]); w = [float(v) for v in sys.argv[2].split(',')]
    print(json.dumps(cs_fast(P, w)))
