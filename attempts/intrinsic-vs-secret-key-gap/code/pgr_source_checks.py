"""Checks for the Pauwels-Gisin-Renner bound-information source (arXiv:2607.25838v2, Table I).
X,Y in {0,1}, Z in {0,1,e}. Slices M_z(x,y) in units of 1/36.
1. exact LP minimum of |u|+|v| over p in [0,1]^3 (quantitative 'no channel Z->J' margin);
2. random channels: check I(X;Y|Zbar) >= E^2/(648 ln 2) with E = |u|+|v| for that channel's split;
3. numerical estimate of I(X;Y down Z) (min over channels with |Zbar| = 3).
"""
import numpy as np, itertools
from scipy.optimize import linprog, minimize
M = {0: np.array([[5, 2], [2, 0]]) / 36, 1: np.array([[0, 2], [2, 5]]) / 36, 2: np.array([[5, 4], [4, 5]]) / 36}
P = sum(M.values()); assert abs(P.sum() - 1) < 1e-12

def mi(N):
    m = N.sum()
    if m <= 0: return 0.0
    Q = N / m; px = Q.sum(1); py = Q.sum(0); r = 0.0
    for i in range(2):
        for j in range(2):
            if Q[i, j] > 0: r += Q[i, j] * np.log2(Q[i, j] / (px[i] * py[j]))
    return m * r

def cmi(W):  # W[z,k]
    return sum(mi(sum(W[z, k] * M[z] for z in range(3))) for k in range(W.shape[1]))

# 1. LP: minimize |u|+|v|, u = -p0/3 + 4p1/3 + pe, v = 2 - 4p0/3 + p1/3 - pe
best = None
for su, sv in itertools.product([1, -1], repeat=2):
    # minimize su*u + sv*v subject to su*u>=0, sv*v>=0
    cu = np.array([-1/3, 4/3, 1]); cv = np.array([-4/3, 1/3, -1]); v0 = 2.0
    c = su * cu + sv * cv
    A = [-su * cu, -sv * cv]; b = [0.0, sv * v0]
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, 1)] * 3)
    if res.success:
        val = res.fun + sv * v0
        if best is None or val < best[0]: best = (val, res.x, su, sv)
print("E_min =", best[0], "at p =", best[1])
Emin = best[0]
print("certified lower bound on I(X;Y down Z) (bits) =", Emin**2 / (648 * np.log(2)))

# 2. random channel checks
rng = np.random.default_rng(1)
worst = 1e9
for trial in range(20000):
    K = rng.integers(1, 7)
    W = rng.dirichlet(np.ones(K) * rng.choice([0.1, 1, 5]), size=3)
    val = cmi(W)
    s = np.array([(W[0, k] + W[1, k]) / 2 + W[2, k] for k in range(K)])
    t = np.array([5/6 * (W[0, k] - W[1, k]) for k in range(K)])
    Kp = t >= 0
    E = np.abs(s[Kp] - t[Kp]).sum() + np.abs(s[~Kp] + t[~Kp]).sum()
    lb = E**2 / (648 * np.log(2))
    assert val >= lb - 1e-12, (val, lb)
    assert E >= Emin - 1e-9
    worst = min(worst, val)
print("random channels: min I(X;Y|Zbar) seen =", worst, "; bound held in all 20000 trials")

# 3. numerical intrinsic information, |Zbar| = 3
def f(th):
    W = np.exp(th.reshape(3, 3)); W /= W.sum(1, keepdims=True); return cmi(W)
vals = []
for trial in range(60):
    r = minimize(f, rng.normal(0, 2, 9), method='Nelder-Mead', options={'maxiter': 4000, 'xatol': 1e-9, 'fatol': 1e-12})
    vals.append(r.fun)
print("numerical I(X;Y down Z) estimate (min over 60 starts, |Zbar|=3) =", min(vals))
print("I(X;Y|Z) =", cmi(np.eye(3)), " I(X;Y) =", mi(P))
