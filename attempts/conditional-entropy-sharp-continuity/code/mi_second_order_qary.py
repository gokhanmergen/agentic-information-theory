"""Checks for 2026-12-07-claude-opus-5-5-qary-mi-second-order.md.

All logs are natural except where 'bits' is stated.  Run:
    python3 attempts/conditional-entropy-sharp-continuity/code/mi_second_order_qary.py [--quick]
Sections:
 1. exact coupling identity (Claim 1) on random instances;
 2. the key inequality  I(P)-I(Q) <= 2h(eps) + eps*ln Pi  (Claim 2) on random instances;
 3. the combinatorial bound  Pi' <= C_d + 2 sqrt2 (d-1) sqrt(eps) + 2(d-1) eps  (Claim 3)
    against a multistart optimiser of Pi';
 4. numerical modulus M_d(eps) on [d]x[d] (P diagonal) against 2h(eps)+eps*log2 C_d (bits)
    (Claim 6, numerical evidence only);
 5. the homogeneous block-tangent certificate for d = 3 fails (Claim 7).
Floating point only; nothing here is a proof.
"""
import sys, warnings
import numpy as np
from scipy.optimize import minimize
warnings.filterwarnings("ignore")
QUICK = "--quick" in sys.argv
rng = np.random.default_rng(20261207)

def eta(x):
    x = np.asarray(x, float)
    return np.where(x > 0, -x * np.log(np.where(x > 0, x, 1.0)), 0.0)
def H(v): v = np.asarray(v, float).ravel(); return float(eta(v).sum() - eta(v.sum()))
def I(T): return H(T.sum(1)) + H(T.sum(0)) - H(T)
def hn(e): return float(eta(e) + eta(1 - e))
def C(d): return max((k - 1) * (d - k) / k for k in range(2, d))
def binh(x, y):  # x*h(y/x) homogeneous, x>=y>=0
    return float(eta(y) + eta(x - y) - eta(x)) if x > 0 else 0.0

def rand_inst(d, eps, sparse=True):
    c = rng.dirichlet(np.ones(d) * (0.3 if sparse else 1)); c *= (1 - eps)
    a = rng.dirichlet(np.ones(d) * (0.3 if sparse else 1)); a *= eps
    B = rng.dirichlet(np.ones(d * d) * (0.3 if sparse else 1)).reshape(d, d) * eps
    if sparse:
        c[rng.random(d) < 0.3] = 0
        if c.sum() == 0: c[0] = 1.0
        c *= (1 - eps) / c.sum()
    return c, a, B

def pieces(c, a, B, eps):
    p = c + a; Q = np.diag(c) + B; qx = Q.sum(1); qy = Q.sum(0); r = B.sum(1); k = B.sum(0)
    Ap = a / eps; Bp = B / eps
    HPEgX = sum(binh(p[i], a[i]) for i in range(len(p)))
    def jsd(cv, v, q):  # I(E;X) = H(q) - [homogeneous entropies of the two components]
        return float(eta(q).sum() - eta(cv).sum() - eta(v).sum() + eta(cv.sum()) + eta(v.sum()))
    IEX = jsd(c, r, qx); IEY = jsd(c, k, qy)
    HEXY = sum(binh(Q[i, i], B[i, i]) for i in range(len(p)))
    rhs = 2 * hn(eps) + eps * H(Ap) - eps * I(Bp) - HPEgX - IEX - IEY - HEXY
    return I(np.diag(p)) - I(Q), rhs, p, Q, qx, qy

def Pi(c, a, B):
    p = c + a; Q = np.diag(c) + B; qx = Q.sum(1); qy = Q.sum(0); Qd = np.diag(Q)
    T = float(np.where(p > 0, a / np.where(p > 0, p, 1), 0).sum())
    G = float(np.where(Qd > 0, qx * qy * c / np.where(Qd > 0, Qd, 1), 0).sum())
    return T * (1 - G)

print("== 1-2: identity and key inequality ==")
worst_id = 0; worst_key = -np.inf; n = 0
for t in range(2000 if QUICK else 20000):
    d = int(rng.integers(2, 7)); eps = float(rng.choice([1e-3, 1e-2, 0.05, 0.1, 0.3, 0.6, 0.9]))
    c, a, B = rand_inst(d, eps, sparse=bool(t % 2))
    lhs, rhs, *_ = pieces(c, a, B, eps)
    worst_id = max(worst_id, abs(lhs - rhs))
    P = Pi(c, a, B)
    bound = 2 * hn(eps) + eps * np.log(P) if P > 0 else -np.inf
    worst_key = max(worst_key, lhs - bound); n += 1
print(f"instances={n}  max|identity error|={worst_id:.2e}  max(lhs - (2h+eps ln Pi))={worst_key:.2e}")

print("== 3: Pi' <= C_d + 2sqrt2(d-1)sqrt(eps) + 2(d-1)eps ==")
def Pi2(th, d, eps):
    e = lambda v: np.exp(np.clip(v, -60, 60))
    c = e(th[:d]); c = c / c.sum() * (1 - eps); a = e(th[d:]); a = a / a.sum() * eps
    return float((a / (c + a)).sum() * (1 - (c ** 2).sum()))
for d in ([3, 4, 6] if QUICK else [3, 4, 5, 6, 8, 10]):
    for eps in [1e-4, 1e-3, 1e-2, 0.05, 0.2]:
        bv = max(-minimize(lambda t: -Pi2(t, d, eps), rng.normal(size=2 * d) * 4, method="L-BFGS-B").fun
                 for _ in range(20 if QUICK else 80))
        bd = C(d) + 2 * np.sqrt(2) * (d - 1) * np.sqrt(eps) + 2 * (d - 1) * eps
        print(f"d={d} eps={eps:<7} max Pi'~{bv:.7f}  C_d={C(d):.4f}  bound={bd:.4f}  ok={bv <= bd + 1e-12}"
              f"  (max Pi'-C_d)/eps={(bv - C(d)) / eps:.3f}")

print("== 4: numerical M_d(eps) (bits) vs 2h+eps log2 C_d ==")
def gap(th, d, eps):
    e = lambda v: np.exp(np.clip(v, -60, 60))
    c = e(th[:d]); c = c / c.sum() * (1 - eps); a = e(th[d:2 * d]); a = a / a.sum() * eps
    B = e(th[2 * d:]).reshape(d, d); B = B / B.sum() * eps
    return (I(np.diag(c + a)) - I(np.diag(c) + B)) / np.log(2)
for d, epss in ([(3, [0.01, 0.1])] if QUICK else
                [(3, [0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.32, 0.35, 0.4]), (4, [0.01, 0.05, 0.1, 0.2, 0.3]),
                 (5, [0.01, 0.05, 0.1, 0.2])]):
    for eps in epss:
        bv = max(-minimize(lambda t: -gap(t, d, eps), rng.normal(size=2 * d + d * d) * 3, method="L-BFGS-B",
                           options={"maxiter": 5000}).fun for _ in range(15 if QUICK else 60))
        blk = (2 * hn(eps) + eps * np.log(C(d))) / np.log(2)
        print(f"d={d} eps={eps:<6} optimiser={bv:.10f}  2h+eps log2 C_d={blk:.10f}  diff={bv - blk:+.2e}")

print("== 5: d=3 homogeneous certificate (tangent at the block family) fails ==")
for eps in [0.005, 0.01, 0.05]:
    c0 = -2 * np.log(1 - eps); L = np.log(1 / eps); K = np.log(1 / (2 * eps)); u = eps  # explicit violator
    p = np.array([1.0, u, u]); Qm = np.diag([1.0, 0, 0])
    psi = I(np.diag(p)) - I(Qm) - c0 * 1.0 - L * 2 * u - K * 0
    print(f"eps={eps}: J(P)-J(Q)-(c0 m + L alpha + K beta) = {psi:.3e} (>0 means certificate fails)")
