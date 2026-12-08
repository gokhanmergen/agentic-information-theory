"""Numerical check of the testing-against-dependence (TAD) saturation theorem.

Setting: P = P_X x P_Y (independent null), Q > 0 with distinct rows Q_{Y|x}.
For TAD, E*(R) = Han(R) = D(P||Q) - inf{ E L(r) : E H(r) >= H(X) - R, E r = P_X },
where r ranges over posteriors P_{X|U=u} and
    L(r) = sum_x r_x D(P_Y||Q_x) - f(r),
    f(r) = min { sum_x r_x D(pi_x||Q_x) : sum_x r_x pi_x = P_Y }.
Theorem (this attempt): D - E*(H(X)-delta) ~ a* delta / log2(1/delta),
    a* = min_{x != x'} [ log2 E_{P_Y} Lambda - E_{P_Y} log2 Lambda ],  Lambda = Q_{x'}/Q_x.
We compute the infimum by an LP over a fine posterior grid (an upper bound on the
true infimum, since the grid restricts the posteriors) and report the normalized
deficit next to a*.  Exact parameters below; deterministic (no randomness).
"""
import numpy as np
from scipy.optimize import minimize, linprog

PX = np.array([0.5, 0.3, 0.2])
PY = np.array([0.25, 0.45, 0.30])
Q = np.array([[0.10, 0.12, 0.08],
              [0.05, 0.20, 0.07],
              [0.09, 0.06, 0.23]])
Q = Q / Q.sum()
QYX = Q / Q.sum(axis=1, keepdims=True)  # rows Q_x
LN2 = np.log(2.0)

def kl(p, q):
    p = np.asarray(p); q = np.asarray(q)
    m = p > 0
    return float(np.sum(p[m] * np.log2(p[m] / q[m])))

def f_val(r):
    """dual: f(r) = max_b sum_y PY b - sum_x r_x ln Z_x(b)  (nats) -> bits."""
    def negdual(b):
        Z = QYX @ np.exp(b)
        val = PY @ b - r @ np.log(Z)
        W = (QYX * np.exp(b)) / Z[:, None]
        grad = PY - r @ W
        return -val, -grad
    res = minimize(negdual, np.zeros(len(PY)), jac=True, method="BFGS",
                   options={"gtol": 1e-13, "maxiter": 2000})
    return -res.fun / LN2

def H(r):
    r = r[r > 0]
    return float(-np.sum(r * np.log2(r)))

dvec = np.array([kl(PY, QYX[x]) for x in range(3)])
def L(r):
    return float(r @ dvec - f_val(r))

# a*
pairs = {}
for x in range(3):
    for xp in range(3):
        if x != xp:
            lam = QYX[xp] / QYX[x]
            pairs[(x, xp)] = np.log2(PY @ lam) - PY @ np.log2(lam)
astar = min(pairs.values())
print("a(x->x') =", {k: round(v, 6) for k, v in pairs.items()})
print("a* =", astar, "attained at", min(pairs, key=pairs.get))

# check first-order expansion L((1-e)e_x + e e_x') / e -> a(x->x')
for (x, xp), a in sorted(pairs.items()):
    for e in [1e-2, 1e-3, 1e-4]:
        r = np.zeros(3); r[x] = 1 - e; r[xp] = e
        print(f"  L/eps  x={x} x'={xp} eps={e:g}: {L(r)/e:.6f}  (a={a:.6f})")

# posterior grid: coarse interior + log-spaced near-vertex rays
pts = []
N = 40
for i in range(N + 1):
    for j in range(N + 1 - i):
        pts.append(np.array([i, j, N - i - j], float) / N)
eps_list = np.logspace(-9, -1, 70)
for x in range(3):
    others = [k for k in range(3) if k != x]
    for e in eps_list:
        for t in np.linspace(0, 1, 11):
            r = np.zeros(3); r[x] = 1 - e
            r[others[0]] = e * t; r[others[1]] = e * (1 - t)
            pts.append(r)
pts = np.array(pts)
Lv = np.array([L(r) if np.max(r) < 1 else 0.0 for r in pts])
Hv = np.array([H(r) for r in pts])
print("grid size", len(pts), " min L off-vertex:", Lv[np.max(pts, axis=1) < 1].min())

def loss(eta):
    # minimize sum w L  s.t. sum w r = PX, sum w = 1 (implied), sum w H >= eta, w >= 0
    A_eq = pts.T
    b_eq = PX
    res = linprog(Lv, A_ub=-Hv[None, :], b_ub=[-eta], A_eq=A_eq, b_eq=b_eq,
                  bounds=(0, None), method="highs")
    return res.fun

print("\n delta      deficit       deficit*log2(1/delta)/delta   (a* = %.6f)" % astar)
for delta in [1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5, 1e-6]:
    v = loss(delta)
    print(f" {delta:8.1e}  {v:12.5e}  {v*np.log2(1/delta)/delta:10.6f}")

# Explicit two-posterior construction from the proof (upper bound on the loss):
# posterior (1-e) e_x + e e_x' with weight P(x)/(1-e), remaining mass on vertices.
from scipy.optimize import brentq
def construction(eta, x, xp):
    w = lambda e: PX[x] / (1 - e)
    g = lambda e: w(e) * H(np.array([1 - e, e])) - eta
    e = brentq(g, 1e-300, 0.4)
    r = np.zeros(3); r[x] = 1 - e; r[xp] = e
    return w(e) * L(r)
print("\n delta      LP-deficit    best-construction   ratio LP/constr   (a*/(log2(1/delta)/delta))-scale check")
for delta in [1e-2, 1e-3, 1e-4, 1e-5, 1e-6]:
    v = loss(delta)
    c = min(construction(delta, x, xp) for (x, xp) in pairs)
    print(f" {delta:8.1e}  {v:12.5e}  {c:12.5e}      {v/c:8.5f}")
# leading-order check at much smaller delta: L(r) is replaced by its first-order value
# e*a(x->x') (the numerical dual loses precision below e ~ 1e-9); this isolates the
# slow log(1/delta)/log(1/e) convergence of the normalized deficit to a*.
print("\n first-order construction: delta, v*log2(1/delta)/delta  -> a*")
for delta in [1e-8, 1e-16, 1e-32, 1e-64, 1e-128, 1e-256]:
    best = np.inf
    for (x, xp), a in pairs.items():
        w = lambda e: PX[x] / (1 - e)
        # solve in t = log(e) (relative precision); -(1-e)log2(1-e) via log1p
        hb = lambda e: -(1 - e) * np.log1p(-e) / np.log(2) - e * np.log2(e)
        t = brentq(lambda t: np.log(w(np.exp(t)) * hb(np.exp(t))) - np.log(delta), -740, np.log(0.4), xtol=1e-14)
        e = np.exp(t)
        best = min(best, w(e) * e * a)
    print(f" {delta:8.1e}  {best*np.log2(1/delta)/delta:10.6f}")
