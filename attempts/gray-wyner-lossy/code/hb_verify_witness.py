"""Independent re-evaluation (plain loops, dict marginals) of the saved HB test channel q(u0,u1,u2|x)."""
import itertools, math, numpy as np
from collections import defaultdict
q = np.load('hb_inner_witness.npy'); e, p = 0.45, 0.11
W1 = {0: {0: 1-e, 2: e}, 1: {1: 1-e, 2: e}}; W2 = {0: {0: 1-p, 1: p}, 1: {0: p, 1: 1-p}}
J = {}
for x in (0, 1):
    for z1, a in W1[x].items():
        for z2, b in W2[x].items():
            for u in itertools.product(*map(range, q.shape[1:])):
                J[(x, z1, z2) + u] = 0.5*a*b*q[(x,) + u]
def H(idx):
    m = defaultdict(float)
    for k, v in J.items(): m[tuple(k[i] for i in idx)] += v
    return -sum(v*math.log2(v) for v in m.values() if v > 0)
I = lambda A, B, C: H(A+C) + H(B+C) - H(A+B+C) - H(C)
X, Z1, Z2, U0, U1, U2 = [0], [1], [2], [3], [4], [5]
R = max(I(X, U0, Z1), I(X, U0, Z2)) + I(X, U1, U0+Z1) + I(X, U2, U0+Z2)
def Dist(obs):
    m = defaultdict(lambda: [0.0, 0.0])
    for k, v in J.items(): m[tuple(k[i] for i in obs)][k[0]] += v
    return sum(min(t) for t in m.values())
print(f"witness: R = {R:.6f}, D1 = {Dist(Z1+U0+U1):.7f}, D2 = {Dist(Z2+U0+U2):.7f}")
print(f"  I(X;U0|Z1)={I(X,U0,Z1):.5f}  I(X;U0|Z2)={I(X,U0,Z2):.5f}  I(X;U1|U0Z1)={I(X,U1,U0+Z1):.5f}  I(X;U2|U0Z2)={I(X,U2,U0+Z2):.5f}")
