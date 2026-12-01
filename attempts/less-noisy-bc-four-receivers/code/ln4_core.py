"""Core numerics for the 4-receiver less-noisy broadcast channel (binary input).

Everything is a function of q = P(X = 1) on a uniform grid of [0, 1].

* mi(W, q)            : I(X; Y) for channel matrix W (2 x |Y|), vectorised in q.
* uce(f)              : upper concave envelope of grid values f (exact on the grid,
                        i.e. the best mixture of grid points; this is an ACHIEVABLE value).
* sup_support(Ws, lam): support function of the K-level superposition region
                        max sum_l lam_l R_l, computed by the nested-envelope formula
                          f_1 = lam_1 I_1 - lam_2 I_2,
                          f_l = C[f_{l-1}] + lam_l I_l - lam_{l+1} I_{l+1},
                          h   = max_q ( C[f_{K-1}] + lam_K I_K ).
  Grid values are achievable (mixtures of grid inputs), so h_grid <= h_true;
  the grid error is O(grid spacing * log) and is reported empirically.
* less_noisy_defect(W1, W2): max over the grid of the discrete second difference of
  I_1 - I_2; W1 >= W2 (less noisy) iff I_1 - I_2 is concave in q (van Dijk 1997).
"""
import numpy as np

LOG2 = np.log(2.0)


def xlogx(p):
    p = np.asarray(p, dtype=float)
    out = np.zeros_like(p)
    m = p > 0
    out[m] = p[m] * np.log2(p[m])
    return out


def mi(W, q):
    """I(X;Y) in bits, X ~ Bern(q), channel rows W[0], W[1]."""
    W = np.asarray(W, float)
    q = np.asarray(q, float)
    py = np.outer(1 - q, W[0]) + np.outer(q, W[1])
    Hy = -xlogx(py).sum(axis=1)
    Hrow = -xlogx(W).sum(axis=1)
    return Hy - ((1 - q) * Hrow[0] + q * Hrow[1])


def uce(f):
    """Upper concave envelope on a uniform grid (monotone chain hull)."""
    n = len(f)
    x = np.arange(n, dtype=float)
    hull = []
    for i in range(n):
        while len(hull) >= 2:
            i0, i1 = hull[-2], hull[-1]
            # remove i1 if it lies on or below segment i0 -> i
            if (f[i1] - f[i0]) * (i - i0) <= (f[i] - f[i0]) * (i1 - i0) + 1e-15:
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(x, np.array(hull, float), f[hull])


def sup_support(Ws, lam, N=4001, return_curve=False):
    """Support of the K-level superposition region (receivers ordered strongest first)."""
    q = np.linspace(0, 1, N)
    I = [mi(W, q) for W in Ws]
    K = len(Ws)
    g = np.zeros(N)  # C[f_{l-1}] accumulated
    for l in range(K - 1):
        f = g + lam[l] * I[l] - lam[l + 1] * I[l + 1]
        g = uce(f)
    tot = g + lam[K - 1] * I[K - 1]
    if return_curve:
        return tot.max(), q, tot
    return tot.max()


def less_noisy_defect(W1, W2, N=20001):
    """max second difference of I1 - I2 (<= ~0 means concave => W1 less noisy than W2)."""
    q = np.linspace(0, 1, N)
    d = mi(W1, q) - mi(W2, q)
    sd = d[2:] - 2 * d[1:-1] + d[:-2]
    return sd.max()


def bsc(p):
    return np.array([[1 - p, p], [p, 1 - p]])


def bec(e):
    return np.array([[1 - e, e, 0.0], [0.0, e, 1 - e]])


def degraded_lp(W1, W2):
    """Is W2 = W1 @ T for a stochastic T?  Returns min max-abs residual via LP."""
    from scipy.optimize import linprog
    a, b = W1.shape[1], W2.shape[1]
    nT = a * b
    # variables: T (a x b) flattened, t (slack); minimise t s.t. |W1 T - W2| <= t
    c = np.zeros(nT + 1); c[-1] = 1
    A, rhs = [], []
    for x in range(W1.shape[0]):
        for z in range(b):
            row = np.zeros(nT + 1)
            for y in range(a):
                row[y * b + z] = W1[x, y]
            r1 = row.copy(); r1[-1] = -1; A.append(r1); rhs.append(W2[x, z])
            r2 = -row; r2[-1] = -1; A.append(r2); rhs.append(-W2[x, z])
    Aeq = np.zeros((a, nT + 1)); beq = np.ones(a)
    for y in range(a):
        Aeq[y, y * b:(y + 1) * b] = 1
    res = linprog(c, A_ub=np.array(A), b_ub=np.array(rhs), A_eq=Aeq, b_eq=beq,
                  bounds=[(0, None)] * (nT + 1), method="highs")
    return res.fun
