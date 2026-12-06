"""Check Claim 3 of 2026-12-03-codex-attack-more-capable.md with exact moment-measure criteria for BMS channels.
A BMS channel = tagged mixture of BSC(d) with weights; put u = (1-2d)^2 (erasure: u=0).  With s = 1-2p,
  J(s) = sum_k m_k (1 - s^{2k}) / (2k(2k-1) ln2),   m_k = E[u^k]   (k >= 1).
 * more capable  Y_i >= Y_j  <=>  J_i(s) >= J_j(s) for all s in [0,1]
 * less noisy    Y_i >= Y_j  <=>  J_i - J_j concave in p  <=>  G(x) = E_i[u/(1-u x)] - E_j[u/(1-u x)] >= 0, x in [0,1]
   (second derivative in s of (1-s^{2k}) is -2k(2k-1)s^{2k-2}; sum_k u^k x^{k-1} = u/(1-ux), x = s^2).
 * convexity of F_j o F_i^{-1} checked directly on the parametric curve (J_i(s), J_j(s)), s in [0,1)."""
import numpy as np
h = lambda q: 0.0 if q <= 0 or q >= 1 else -q*np.log2(q) - (1-q)*np.log2(1-q)
Y = {1: [(18/25, 1/1000)],                       # (weight, crossover); remaining 7/25 mass erased (u=0)
     2: [(.5, 1/20), (.5, 3/50)],
     3: [(.5, 7/100), (.5, 2/25)]}
def J(ch, s):  # exact: mixture of BSC profiles at input p=(1-s)/2
    p = (1-s)/2
    return sum(w*(h(p*(1-d)+(1-p)*d) - h(d)) for w, d in ch)
def G(chi, chj, x):
    f = lambda ch: sum(w*(1-2*d)**2/(1-(1-2*d)**2*x) for w, d in ch)
    return f(chi) - f(chj)
S = np.linspace(0, 0.999, 4000); X = np.linspace(0, 1, 4001)
for i, j in [(1, 2), (2, 3), (1, 3)]:
    mc = min(J(Y[i], s) - J(Y[j], s) for s in S)
    ln = min(G(Y[i], Y[j], x) for x in X)
    print(f"Y{i} vs Y{j}: min_s (J_i - J_j) = {mc:+.5f} (more capable iff >= 0);  min_x G = {ln:+.5f} (less noisy iff >= 0)")
for i, j in [(1, 2), (2, 3)]:
    a = np.array([J(Y[i], s) for s in S]); b = np.array([J(Y[j], s) for s in S])
    o = np.argsort(a); a, b = a[o], b[o]
    slope = np.diff(b)/np.diff(a)
    print(f"F{j} o F{i}^-1 convex on grid: {bool(np.all(np.diff(slope) >= -1e-9))} (min slope increment {np.diff(slope).min():+.2e})")
