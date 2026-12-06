"""Best Ingleton score  I_ingleton / H(X1X2X3X4)  over joint laws on A^4 (softmax multistart L-BFGS),
Ingleton_{12} = I(1;2|3)+I(1;2|4)+I(3;4)-I(1;2) (>=0 for linear ranks).  Reported values are attained
by explicit laws (upper bounds on the true minimum over all finite laws)."""
import sys, numpy as np
from scipy.optimize import minimize
A = int(sys.argv[1]); starts = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
def ent(p, mask):
    axes = tuple(a for a in range(4) if not (mask >> a) & 1)
    m = p.sum(axis=axes) if axes else p
    m = m[m > 1e-300]; return float(-(m*np.log2(m)).sum())
def score(z):
    p = np.exp(z - z.max()); p /= p.sum(); p = p.reshape((A,)*4)
    H = [ent(p, m) for m in range(16)]
    I = lambda a, b, c=0: H[a|c] + H[b|c] - H[a|b|c] - H[c]
    ing = I(1, 2, 4) + I(1, 2, 8) + I(4, 8) - I(1, 2)
    return ing / max(H[15], 1e-9)
best = (np.inf, None)
for s in range(starts):
    r = minimize(score, rng.normal(scale=rng.choice([1, 3, 6]), size=A**4), method="L-BFGS-B", options={"maxiter": 2000})
    if r.fun < best[0]: best = (r.fun, r.x)
print(f"A={A}: best Ingleton score {best[0]:.6f} over {starts} starts (known record about -0.089373, Mao-Thill-Hassibi)")
