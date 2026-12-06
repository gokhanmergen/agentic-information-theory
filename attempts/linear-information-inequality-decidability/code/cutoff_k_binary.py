"""Numerical lower bound on the least cutoff-valid k in the family 88J + 88kP + H(ijkl) >= 0
(2026-12-03-codex-next-entropy.md, Claim 3) for laws of four variables on alphabet size A each.
Any law with P>0 and 88J+H<0 forces k > -(88J+H)/(88P).  We maximize that ratio by multistart L-BFGS
over softmax-parametrized joint laws.  Reported values are achieved by explicit laws (lower bounds only)."""
import sys, itertools, numpy as np
from scipy.optimize import minimize
A = int(sys.argv[1]) if len(sys.argv) > 1 else 2
starts = int(sys.argv[2]) if len(sys.argv) > 2 else 400
shape = (A,) * 4
def ent(p, mask):
    axes = tuple(a for a in range(4) if not (mask >> a) & 1)
    m = p.sum(axis=axes) if axes else p
    m = m[m > 1e-300]; return float(-(m * np.log2(m)).sum())
def funcs(p):
    H = [ent(p, m) for m in range(16)]
    I = lambda a, b, c=0: H[a | c] + H[b | c] - H[a | b | c] - H[c]
    i, j, k, l = 1, 2, 4, 8
    J = I(k, l, i) + I(k, l, j) + I(i, j) - I(k, l)
    P = sum(H[15] - H[15 & ~a] for a in (i, j, k, l)) + I(i, j, k) + I(i, j, l) + I(k, l, i) + I(k, l, j) + I(k, l, i | j)
    return J, P, H[15]
def obj(z):
    p = np.exp(z - z.max()); p /= p.sum(); p = p.reshape(shape)
    J, P, Hj = funcs(p)
    num = -(88 * J + Hj)
    return -num / (88 * P + 1e-9)
rng = np.random.default_rng(0); best = (-np.inf, None)
for s in range(starts):
    z0 = rng.normal(scale=rng.choice([0.5, 2, 5]), size=A ** 4)
    r = minimize(obj, z0, method="L-BFGS-B", options={"maxiter": 400})
    if -r.fun > best[0]: best = (-r.fun, r.x)
p = np.exp(best[1] - best[1].max()); p /= p.sum(); p = p.reshape(shape)
J, P, Hj = funcs(p)
print(f"A={A}: best ratio {best[0]:.4f}  (J={J:.5f}, P={P:.3e}, H={Hj:.4f}); least cutoff-valid k > {max(best[0],0):.3f}")
