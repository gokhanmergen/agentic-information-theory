"""Check Claim 1 of 2026-12-03-codex-attack-multiple-descriptions.md (fair binary source, Hamming, D0 = 0):
  S(D) = min over p in [2D, 1/2] of f(p, D) = 2 - h(p) + 2 h(p - D) - H(1-p, D, D, p-2D)   (bits),
with the parametrization  alpha = (t-1)^2/(2t), beta = (t^2-1)/2, D = 1/(2 + 1/alpha + 1/beta), p = 1 - D/alpha,
1 < t < 1 + sqrt 2.  Checks: (i) parametrized p equals the numerical argmin of f(., D) on [2D, 1/2] and is unique;
(ii) t -> 1+sqrt2 gives D* = (sqrt2 - 1)/2, p -> 1/2, S -> 1;  (iii) S is decreasing and convex on (0, D*)."""
import numpy as np
from scipy.optimize import minimize_scalar
def h(x): x = np.clip(x, 1e-300, 1); y = np.clip(1-x, 1e-300, 1); return -(x*np.log2(x) + y*np.log2(y))
def H(*ps):
    ps = np.array(ps); ps = ps[ps > 0]; return -np.sum(ps*np.log2(ps))
f = lambda p, D: 2 - h(p) + 2*h(p - D) - H(1-p, D, D, p - 2*D)
Ds, Ss, worst = [], [], 0
for t in np.linspace(1.02, 1+np.sqrt(2)-1e-4, 60):
    al = (t-1)**2/(2*t); be = (t*t-1)/2; D = 1/(2 + 1/al + 1/be); p = 1 - D/al
    grid = np.linspace(2*D + 1e-12, 0.5, 200001); vals = f(grid, D) if False else np.array([f(q, D) for q in grid[::200]])
    res = minimize_scalar(lambda q: f(q, D), bounds=(2*D + 1e-12, 0.5), method='bounded', options={'xatol': 1e-13})
    # uniqueness: count local minima on a coarse grid
    nmin = int(np.sum((vals[1:-1] < vals[:-2]) & (vals[1:-1] < vals[2:])))
    worst = max(worst, abs(res.x - p))
    Ds.append(D); Ss.append(f(p, D))
    if abs(res.x - p) > 1e-6 or nmin > 1: print(f"  t={t:.4f} D={D:.5f}: param p={p:.8f}, argmin={res.x:.8f}, #local minima={nmin}")
print(f"(i) max |p_param - argmin| over 60 t-values: {worst:.2e}")
t = 1 + np.sqrt(2); al = (t-1)**2/(2*t); be = (t*t-1)/2; D = 1/(2 + 1/al + 1/be); p = 1 - D/al
print(f"(ii) t=1+sqrt2: D = {D:.12f} (D* = {(np.sqrt(2)-1)/2:.12f}), p = {p:.12f}, S = {f(p, D):.12f}")
Ds, Ss = np.array(Ds), np.array(Ss); o = np.argsort(Ds); Ds, Ss = Ds[o], Ss[o]
dS = np.diff(Ss)/np.diff(Ds); d2 = np.diff(dS)
print(f"(iii) decreasing: {bool(np.all(dS < 0))}; convex (secant slopes increasing): {bool(np.all(d2 > -1e-9))}")
for D0 in [0.02, 0.05, 0.1, 0.15, 0.2]:
    i = np.argmin(abs(Ds - D0)); print(f"   D={Ds[i]:.4f}: S={Ss[i]:.6f}")
