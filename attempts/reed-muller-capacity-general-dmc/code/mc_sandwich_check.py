"""Numerical test of Claim 1 of 2026-12-03-codex-attack-reed-muller-dmc.md:
if uniform input is capacity-achieving for a binary-input channel W (D(W0||Wbar) = D(W1||Wbar)),
then BSC(I) <=_mc W <=_mc BEC(I), i.e. I_p(BSC) <= I_p(W) <= I_p(BEC) for every input bias p,
where all three have uniform-input information I.  Random asymmetric channels are tuned to the
uniform-optimal condition by a 1-D root find; then the sandwich is checked on a fine grid of p."""
import numpy as np
from scipy.optimize import brentq
rng = np.random.default_rng(7)
def H(v): v = v[v > 0]; return -(v*np.log2(v)).sum()
def Ip(W, p): q = np.array([p, 1-p]); return H(q @ W) - (q[0]*H(W[0]) + q[1]*H(W[1]))
def h(x): return 0 if x <= 0 or x >= 1 else -x*np.log2(x)-(1-x)*np.log2(1-x)
def kl(a, b): m = a > 0; return (a[m]*np.log2(a[m]/b[m])).sum()
worst_low, worst_high, n_ok, n_tried = np.inf, np.inf, 0, 0
ps = np.linspace(1e-4, 1-1e-4, 2001)
while n_ok < 300 and n_tried < 20000:
    n_tried += 1
    k = rng.integers(2, 6)
    W0 = rng.dirichlet(np.ones(k)*0.7); A = rng.dirichlet(np.ones(k)*0.7); B = rng.dirichlet(np.ones(k)*0.7)
    def delta(t):
        W1 = (1-t)*A + t*B; Wb = (W0+W1)/2; return kl(W0, Wb) - kl(W1, Wb)
    if delta(0)*delta(1) > 0: continue
    t = brentq(delta, 0, 1, xtol=1e-14); W = np.vstack([W0, (1-t)*A + t*B])
    I = Ip(W, 0.5)
    if I < 1e-3 or I > 0.999: continue
    if np.allclose(sorted(W[0]), sorted(W[1]), atol=1e-6): continue   # skip (near-)symmetric rows
    eps = brentq(lambda e: 1 - h(e) - I, 1e-15, 0.5)
    S = np.array([[1-eps, eps], [eps, 1-eps]]); E = np.array([[I, 0, 1-I], [0, I, 1-I]])
    for p in ps:
        iw, is_, ie = Ip(W, p), Ip(S, p), Ip(E, p)
        worst_low = min(worst_low, iw - is_); worst_high = min(worst_high, ie - iw)
    n_ok += 1
print(f"channels tested: {n_ok} (from {n_tried} draws), grid of {len(ps)} biases each")
print(f"min_p [I_p(W) - I_p(BSC)] = {worst_low:.3e}   (claim: >= 0)")
print(f"min_p [I_p(BEC) - I_p(W)] = {worst_high:.3e}  (claim: >= 0)")
# control: a channel with nonuniform optimum must violate one side
W = np.array([[1.0, 0.0], [0.5, 0.5]])  # Z-channel
I = Ip(W, 0.5); eps = brentq(lambda e: 1 - h(e) - I, 1e-15, 0.5); S = np.array([[1-eps, eps], [eps, 1-eps]])
print("Z-channel control: min_p [I_p(Z) - I_p(BSC)] =", f"{min(Ip(W,p)-Ip(S,p) for p in ps):.3e}", "(expected < 0)")
