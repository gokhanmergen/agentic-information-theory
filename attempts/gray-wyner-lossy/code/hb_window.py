"""Two-decoder Heegard-Berger (R1=R2=0) benchmark of 2026-11-26-gemini-4-neon.md, Claim 5:
X ~ Bern(1/2), Z1 = BEC(e)(X), Z2 = BSC(p)(X) independent, Hamming distortion D1 = D2 = D.
 inner : R_HB = min max_j I(X;U0|Zj) + I(X;U1|U0,Z1) + I(X;U2|U0,Z2)   (U0,U1,U2) - X - (Z1,Z2)
 outer : enhancement -- give one decoder both side informations; the resulting HB problem is
         physically degraded (Zj is a function of (Z1,Z2)) and its rate is the known degraded HB formula
           R_deg(weak=Zj) = min I(X;W|Zj) + I(X;V|W,Z1,Z2),
         with x1hat(W,Z_weak) for the weak decoder and x2hat(W,V,Z1,Z2) for the strong one.
         Enhancing either decoder can only lower the rate, so R >= max_j R_deg(weak=Zj).
Both are nonconvex minimizations done by multistart penalty L-BFGS: the reported inner value is attained
by an explicit test channel (an upper bound on R_HB); the reported outer values are numerical minima
(NOT certified lower bounds).  Also reported: certified max(WZ1, WZ2)."""
import sys, numpy as np
from scipy.optimize import minimize
e, p, D = 0.45, 0.11, 0.05
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
STARTS = int(sys.argv[2]) if len(sys.argv) > 2 else 60
PX = np.array([.5, .5])
W1 = np.array([[1-e, 0, e], [0, 1-e, e]])          # BEC: outputs 0,1,erasure
W2 = np.array([[1-p, p], [p, 1-p]])
PZ = np.einsum('xa,xb->xab', W1, W2)               # P(z1,z2|x)
def H(m):
    m = m[m > 1e-300]; return float(-(m*np.log2(m)).sum())
def cmi(P, A, B, C):
    """I(A;B|C) for joint array P with axes labelled by tuples of indices."""
    ax = range(P.ndim)
    def h(S):
        drop = tuple(a for a in ax if a not in S)
        return H(P.sum(axis=drop) if drop else P)
    return h(set(A)|set(C)) + h(set(B)|set(C)) - h(set(A)|set(B)|set(C)) - h(set(C))
def dist(P, keep):
    drop = tuple(a for a in range(P.ndim) if a != 0 and a not in keep)
    M = P.sum(axis=drop) if drop else P           # axis 0 = x
    return float(M.min(axis=0).sum())             # binary X: Bayes error
def chan(z, shape):
    z = z.reshape((2,) + shape); z = z - z.max(axis=tuple(range(1, z.ndim)), keepdims=True)
    q = np.exp(z); return q / q.sum(axis=tuple(range(1, q.ndim)), keepdims=True)
# axes of joint: 0 x, 1 z1, 2 z2, then auxiliaries
def inner(z, ret=False, a=3, b=3):
    q = chan(z, (a, b, b))
    P = np.einsum('x,xab,xuvw->xabuvw', PX, PZ, q)
    r0 = max(cmi(P, [0], [3], [1]), cmi(P, [0], [3], [2]))
    R = r0 + cmi(P, [0], [4], [3, 1]) + cmi(P, [0], [5], [3, 2])
    d1, d2 = dist(P, [1, 3, 4]), dist(P, [2, 3, 5])
    return (R, d1, d2) if ret else R + 400*(max(0, d1-D)**2 + max(0, d2-D)**2)*100
def outer(z, weak, ret=False, a=3, b=3):
    q = chan(z, (a, b))
    P = np.einsum('x,xab,xuv->xabuv', PX, PZ, q)
    R = cmi(P, [0], [3], [weak]) + cmi(P, [0], [4], [3, 1, 2])
    d1, d2 = dist(P, [weak, 3]), dist(P, [1, 2, 3, 4])
    return (R, d1, d2) if ret else R + 400*(max(0, d1-D)**2 + max(0, d2-D)**2)*100
def best(f, n, *args):
    out = (np.inf, None)
    for _ in range(STARTS):
        r = minimize(f, rng.normal(scale=rng.choice([1, 3, 8]), size=n), args=args, method='L-BFGS-B',
                     options={'maxiter': 3000})
        R, d1, d2 = f(r.x, *args, True)
        if d1 <= D + 2e-4 and d2 <= D + 2e-4 and R < out[0]: out = (R, (d1, d2))
    return out
h = lambda t: 0 if t <= 0 or t >= 1 else -t*np.log2(t) - (1-t)*np.log2(1-t)
wz1 = e*(1 - h(D/e))
ts = np.linspace(1e-4, p, 4000); g = np.array([h(p*(1-t)+(1-p)*t) - h(t) for t in ts])
# lower convex envelope of g on [0,p] joined with (p,0), evaluated at D
wz2 = min(((p-D)/(p-t))*gt for t, gt in zip(ts, g) if t <= D)
if __name__ == "__main__":
  print(f"e={e} p={p} D={D}: certified max(WZ1={wz1:.4f}, WZ2={wz2:.4f}) = {max(wz1, wz2):.4f}")
  Ri = best(inner, 2*27, ); print(f"inner R_HB (attained, upper bound) = {Ri[0]:.4f} at D=({Ri[1][0]:.4f},{Ri[1][1]:.4f})")
  Ro1 = best(outer, 2*9, 1); print(f"outer, decoder 2 enhanced (weak=Z1)  = {Ro1[0]:.4f}  [numerical min]")
  Ro2 = best(outer, 2*9, 2); print(f"outer, decoder 1 enhanced (weak=Z2)  = {Ro2[0]:.4f}  [numerical min]")
  print(f"window: {max(wz1, wz2, Ro1[0], Ro2[0]):.4f} <= R*(D,D) <= {Ri[0]:.4f}")
