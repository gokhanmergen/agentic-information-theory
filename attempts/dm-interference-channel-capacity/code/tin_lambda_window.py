"""NXY clean-Z channel: Pr(Y=0 | T, S) = [[1, 1/2], [1, 0]] (rows T, columns S); receiver 2 sees S.
k-letter treating-interference-as-noise (TIN) support:
  s_k(lam) = max over independent laws P on {0,1}^k (for T^k) and Q on {0,1}^k (for S^k) of
             [lam * I(T^k; Y^k) + H(S^k)] / k     (bits).
2026-12-02-codex-solve-wave2.md proves s_1 = capacity support for lam <= 7/6.  Here: s_1 by a fine 2-D grid +
refinement, s_2 and s_3 by multistart L-BFGS on softmax parameters; report the smallest lam on a grid where
s_k > s_1 + 1e-7 (multi-letter strictly better, so one-letter TIN is not optimal there)."""
import itertools, sys, numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(0)
M0 = np.array([[1.0, 0.5], [1.0, 0.0]])
def setup(k):
    words = np.array(list(itertools.product((0, 1), repeat=k)))
    # P(y^k | t^k, s^k) as array [t, s, y]
    W = np.ones((2**k, 2**k, 2**k))
    for ti, t in enumerate(words):
        for si, s in enumerate(words):
            for yi, y in enumerate(words):
                p = 1.0
                for j in range(k):
                    p0 = M0[t[j], s[j]]; p *= p0 if y[j] == 0 else 1 - p0
                W[ti, si, yi] = p
    return W
def Hb(p): p = p[p > 1e-300]; return -np.sum(p*np.log2(p))
def value(P, Q, W, lam, k):
    WT = np.einsum('s,tsy->ty', Q, W)          # channel T^k -> Y^k with S^k averaged
    PY = P @ WT
    I = Hb(PY) - sum(P[t]*Hb(WT[t]) for t in range(len(P)))
    return (lam*I + Hb(Q))/k
def s_k(k, lam, W, starts=12):
    n = 2**k; best = -1
    sm = lambda z: np.exp(z - z.max())/np.exp(z - z.max()).sum()
    f = lambda z: -value(sm(z[:n]), sm(z[n:]), W, lam, k)
    for _ in range(starts):
        r = minimize(f, rng.normal(size=2*n)*1.5, method='L-BFGS-B')
        best = max(best, -r.fun)
    return best
W1, W2, W3 = setup(1), setup(2), setup(3)
def s1(lam):
    g = np.linspace(1e-6, 1-1e-6, 801); best = -1
    for a in g:
        for b in g[::4]:
            best = max(best, value(np.array([1-a, a]), np.array([1-b, b]), W1, lam, 1))
    return max(best, s_k(1, lam, W1, starts=20))
if __name__ == "__main__":
    print(f"{'lam':>6} {'s1':>10} {'s2-s1':>10} {'s3-s1':>10}")
    for lam in [1.0, 7/6, 1.2, 1.25, 1.3, 1.35, 1.4, 1.5, 1.6, 1.8, 2.0]:
        a = s1(lam); b = s_k(2, lam, W2); c = s_k(3, lam, W3, starts=16)
        print(f"{lam:6.3f} {a:10.6f} {b - a:+10.2e} {c - a:+10.2e}", flush=True)
