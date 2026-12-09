"""Sanity check of the weak-duality inequality behind hb_dual_certify.py (non-rigorous).
For lam=0, mu1=0.934, mu2=2.6523 the certificate gives, for EVERY HB test channel,
    max(a1,a2) + b1 + b2 + mu1*d1 + mu2*d2 >= K := 0.284846990749 + (mu1+mu2)*0.05,
with d_j the Bayes distortions.  We test this on random test channels and on the saved
witness hb_inner_witness.npy (whose value should be within ~1e-5 of K).
"""
import itertools
import math
from collections import defaultdict

import numpy as np

e, p = 0.45, 0.11
MU1, MU2 = 0.934, 2.6523
K = 0.284846990749 + (MU1 + MU2) * 0.05
W1 = {0: {0: 1 - e, 2: e}, 1: {1: 1 - e, 2: e}}
W2 = {0: {0: 1 - p, 1: p}, 1: {0: p, 1: 1 - p}}


def evaluate(q):
    J = defaultdict(float)
    for x in (0, 1):
        for z1, a in W1[x].items():
            for z2, b in W2[x].items():
                for u in itertools.product(*map(range, q.shape[1:])):
                    J[(x, z1, z2) + u] += 0.5 * a * b * q[(x,) + u]

    def H(idx):
        m = defaultdict(float)
        for k, v in J.items():
            m[tuple(k[i] for i in idx)] += v
        return -sum(v * math.log2(v) for v in m.values() if v > 0)

    def I(A, B, C):
        return H(A + C) + H(B + C) - H(A + B + C) - H(C)

    def dist(obs):
        m = defaultdict(lambda: [0.0, 0.0])
        for k, v in J.items():
            m[tuple(k[i] for i in obs)][k[0]] += v
        return sum(min(t) for t in m.values())

    X, Z1, Z2, U0, U1, U2 = [0], [1], [2], [3], [4], [5]
    R = max(I(X, U0, Z1), I(X, U0, Z2)) + I(X, U1, U0 + Z1) + I(X, U2, U0 + Z2)
    return R, dist(Z1 + U0 + U1), dist(Z2 + U0 + U2)


rng = np.random.default_rng(1)
worst = math.inf
for t in range(1500):
    k = rng.integers(2, 4, size=3)
    alpha = 10.0 ** rng.uniform(-1.5, 0.5)
    q = rng.dirichlet(alpha * np.ones(int(np.prod(k))), size=2).reshape(2, *k)
    R, d1, d2 = evaluate(q)
    worst = min(worst, R + MU1 * d1 + MU2 * d2 - K)
print(f"random channels: min of (R + mu.d - K) = {worst:.3e}  (must be >= 0)")
q = np.load("hb_inner_witness.npy")
R, d1, d2 = evaluate(q)
print(f"witness: R={R:.6f} d1={d1:.7f} d2={d2:.7f}; R + mu.d - K = {R + MU1*d1 + MU2*d2 - K:.3e}")
