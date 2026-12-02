"""Numerical map of the binary CZI family W_eps (Y2 = X2; P(Y1=0|x1,x2): (0,0)->1, (0,1)->eps,
(1,0)->1, (1,1)->0).  eps = 1/2: NXY channel; eps = 1: Y1 = X1 AND X2.

For each eps and lambda prints
  HK1  = max_{HK^(1)} (lam R1 + R2)   via NXY Lemma 1 (g + upper concave envelope in q of f),
         p-grid 801, q-grid 2001 (float; NOT a certificate),
  V_k  = best k-letter TIN value (1/k) max [lam I(X1^k;Y1^k) + H(X2^k)] found by L-BFGS (k=1,2,3),
         fixed seeds; every V_k is attained by an explicit distribution (lower bound on max_{HK^(k)}),
  B*   = the single-letter outer bound of Lemma O1:  max_{p,q} [lam h(y) + Cpsi_p(q)],
         psi_p(r) = h(r) - lam[(1-p) h(r) + p h((1-r)(1-eps))]   (float grid; not certified).
Needs numpy + scipy.  Usage: python eps_scan.py LAM EPS1,EPS2,...
"""
import sys
import numpy as np
from scipy.optimize import minimize


def hh(x):
    x = np.asarray(x, float); out = np.zeros_like(x); m = (x > 0) & (x < 1)
    out[m] = -(x[m] * np.log2(x[m]) + (1 - x[m]) * np.log2(1 - x[m])); return out


def uce(x, f):
    hull = []
    for i in range(len(x)):
        while len(hull) >= 2:
            i1, i2 = hull[-2], hull[-1]
            if (f[i2] - f[i1]) * (x[i] - x[i1]) <= (f[i] - f[i1]) * (x[i2] - x[i1]):
                hull.pop()
            else:
                break
        hull.append(i)
    return np.interp(x, x[hull], f[hull])


G = np.linspace(0, 1, 2001)


def hk1(lam, eps):
    best = -9
    for p in np.linspace(0, 1, 801):
        y = (1 - G) * (1 - p * eps)
        HY = hh(y); HYgX1 = (1 - p) * hh(G) + p * hh((1 - G) * (1 - eps)); HYgX1X2 = p * (1 - G) * hh(np.array(eps))
        g = HY - HYgX1X2
        f = hh(G) - (HYgX1 - HYgX1X2) + (lam - 1) * (HY - HYgX1)
        best = max(best, (g + uce(G, f)).max())
    return best


def bstar(lam, eps):
    best = -9
    for p in np.linspace(0, 1, 801):
        psi = hh(G) - lam * ((1 - p) * hh(G) + p * hh((1 - G) * (1 - eps)))
        best = max(best, (lam * hh((1 - G) * (1 - p * eps)) + uce(G, psi)).max())
    return best


def chan(eps):
    W = np.zeros((2, 2, 2)); W[0, 0] = [1, 0]; W[0, 1] = [eps, 1 - eps]; W[1, 0] = [1, 0]; W[1, 1] = [0, 1]; return W


def Wk(W, k):
    M = W
    for _ in range(k - 1):
        M = np.einsum('abc,def->adbecf', M, W).reshape(M.shape[0] * 2, M.shape[1] * 2, M.shape[2] * 2)
    return M


def Hs(p):
    p = p[p > 1e-300]; return float(-(p * np.log2(p)).sum())


def tin(p1, p2, M, lam, k):
    J = p1[:, None, None] * p2[None, :, None] * M
    I = Hs(J.sum((0, 1))) + Hs(p1) - Hs(J.sum(1).ravel())
    return (lam * I + Hs(p2)) / k


def sm(v):
    v = v - v.max(); e = np.exp(v); return e / e.sum()


def Vk(lam, eps, k, restarts, seed):
    M = Wk(chan(eps), k); n = 2 ** k; rng = np.random.default_rng(seed); best = -1
    inits = [rng.normal(scale=2, size=2 * n) for _ in range(restarts)]
    rep = np.full(n, -20.0); rep[0] = 0; rep[-1] = 0; nz = np.zeros(n); nz[0] = -20
    inits.append(np.concatenate([rep, nz]))          # repetition X1, X2 never all-zero
    inits.append(np.concatenate([rep, np.zeros(n)]))
    for z0 in inits:
        r = minimize(lambda z: -tin(sm(z[:n]), sm(z[n:]), M, lam, k), z0, method='L-BFGS-B',
                     options=dict(maxiter=4000))
        best = max(best, -r.fun)
    return best


if __name__ == '__main__':
    lam = float(sys.argv[1])
    for eps in [float(e) for e in sys.argv[2].split(',')]:
        a = hk1(lam, eps); v1 = Vk(lam, eps, 1, 12, 1); v2 = Vk(lam, eps, 2, 12, 2); v3 = Vk(lam, eps, 3, 6, 3)
        b = bstar(lam, eps)
        print(f"lam={lam} eps={eps:.3f}: HK1={a:.6f} V1={v1:.6f} V2={v2:.6f} V3={v3:.6f} "
              f"V2-HK1={v2 - a:+.1e} V3-HK1={v3 - a:+.1e}  B*={b:.5f}", flush=True)
