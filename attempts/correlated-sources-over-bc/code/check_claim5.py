"""Checks for Claim 5 of 2026-12-03-codex-attack-correlated-bc.md:
(a) exact integers: 10^90 < 2^80 3^27 7^63 (i.e. h2(3/10) < 8/9) and (b+1+eta)/(2+eta) = 977/1026;
(b) inequality (5): I(U;A|V)+I(V;A|U) >= I(U;A)/3 for DSBS(q=3/20), random auxiliaries (|A|<=6), plus
    adversarial local minimisation of the ratio;
(c) K((1-2p)t) <= eta K(t), K(t)=1-h2((1-t)/2), eta=(1-2p)^2 at p=3/14 on a grid."""
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import minimize
print("(a)", 10**90 < 2**80 * 3**27 * 7**63, (Fr(8,9)+1+Fr(16,49))/(2+Fr(16,49)) == Fr(977,1026))
q = 3/20; P = np.array([[1-q, q], [q, 1-q]]) / 2
def H(x): x = x[x > 1e-300]; return -(x*np.log2(x)).sum()
def terms(K):  # K[u,v,a] = P(a|u,v)
    J = P[:, :, None] * K                         # joint (u,v,a)
    Huva = H(J.ravel()); Hua = H(J.sum(1).ravel()); Hva = H(J.sum(0).ravel()); Ha = H(J.sum((0,1)))
    Huv = H(P.ravel()); Hu = H(P.sum(1)); Hv = H(P.sum(0))
    I_UA_V = Huv + Hva - Huva - Hv
    I_VA_U = Huv + Hua - Huva - Hu
    I_UA = Hu + Ha - Hua
    return I_UA_V + I_VA_U, I_UA
rng = np.random.default_rng(0); worst = np.inf
def ratio(z, m):
    z = z.reshape(2, 2, m); K = np.exp(z - z.max(2, keepdims=True)); K /= K.sum(2, keepdims=True)
    lhs, iua = terms(K); return lhs / iua if iua > 1e-9 else np.inf
for t in range(3000):
    m = int(rng.integers(2, 7)); z = rng.normal(scale=rng.choice([0.5, 2, 6]), size=4*m)
    worst = min(worst, ratio(z, m))
for t in range(200):
    m = int(rng.integers(2, 5)); r = minimize(lambda z: ratio(z, m), rng.normal(scale=3, size=4*m), method="Nelder-Mead", options={"maxiter": 4000})
    worst = min(worst, r.fun)
print(f"(b) min over auxiliaries of [I(U;A|V)+I(V;A|U)]/I(U;A) = {worst:.5f}  (claim >= 1/3)")
h = lambda x: 0 if x <= 0 or x >= 1 else -x*np.log2(x)-(1-x)*np.log2(1-x)
K = lambda t: 1 - h((1-t)/2); p = 3/14; eta = (1-2*p)**2
print("(c) max_t [K((1-2p)t) - eta K(t)] =", max(K((1-2*p)*t) - eta*K(t) for t in np.linspace(-1, 1, 20001)))
