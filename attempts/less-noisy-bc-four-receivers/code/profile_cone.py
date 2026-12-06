"""Claim 1 of 2026-12-03-codex-attack-less-noisy-four.md: superposition is optimal in weight direction lambda if
  top:    lambda1*J1 - lambda2*J2 = c*J_D   or   bottom: lambda4*J4 - lambda3*J3 = c*J_D
for some finite channel D, c >= 0 (zero oscillation).  For binary input every nonnegative mixture of BSC profiles
g_d(p) = h(p*d) - h(d), d in [0,1/2] (g_0 = h = noiseless) is a channel profile.  We test cone membership by NNLS.
Note: BSC(p) is never less noisy than BEC(e<1) (h has infinite curvature at p=0,1), so binary BEC/BSC less-noisy
chains are BEC^a BSC^b; the open member of the BEC/BSC family is BEC(e1), BSC(p2), BSC(p3), BSC(p4).
 top pair   BEC(e1)/BSC(p2):  f = (1-e1) h - a g_{p2},  a = lambda2/lambda1   (less noisy iff e1 <= 4p2(1-p2))
 bottom pair BSC(p3)/BSC(p4): f = g_{p4} - b g_{p3},     b = lambda3/lambda4   (p3 <= p4)"""
import numpy as np
from scipy.optimize import nnls
h = lambda x: np.where((x <= 0) | (x >= 1), 0.0, -x*np.log2(np.clip(x, 1e-300, 1)) - (1-x)*np.log2(np.clip(1-x, 1e-300, 1)))
P = np.linspace(0, 1, 1601)
g = lambda d: h(P*(1-d) + (1-P)*d) - h(np.array(d))
ds = np.concatenate([[0], np.geomspace(1e-5, 0.5, 600)])
Dict = np.stack([g(d) for d in ds], axis=1)
def in_cone(f):
    x, r = nnls(Dict, f); return r / max(np.linalg.norm(f), 1e-12) < 1e-5
def sweep(fa, grid):
    ok = [a for a in grid if in_cone(fa(a))]
    return (min(ok), max(ok)) if ok else None
grid = np.linspace(0, 1.5, 301)
for e1, p2 in [(0.3, 0.1), (0.33, 0.1), (0.2, 0.11), (0.35, 0.11)]:
    tag = "degraded" if e1 <= 2*p2 else ("less-noisy, not degraded" if e1 <= 4*p2*(1-p2) else "NOT less noisy")
    print(f"top BEC({e1})/BSC({p2}) [{tag}]: (1-e1)h - a*g_p2 in BSC-profile cone for a in {sweep(lambda a: (1-e1)*h(P) - a*g(p2), grid)}")
for p3, p4 in [(0.1, 0.105), (0.1, 0.2), (0.05, 0.3)]:
    print(f"bottom BSC({p3})/BSC({p4}): g_p4 - b*g_p3 in cone for b in {sweep(lambda b: g(p4) - b*g(p3), grid)}")
