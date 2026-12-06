"""Exact check of Claim 2 of 2026-12-02-codex-open-entropy.md.  V circulant with first row (16,4,1,4)/25 on Z_4;
state s = x gives the V row, s != x gives (V row + point mass at x)/2.  Coupling: Y_s = Y_V w.p. 1/2, else x.
Criterion of Claim 1 on that coupling's support: V(x|x)/V(x|x') >= V(y|x)/V(y|x') for all y, x' (support pairs are
(y,y) and (y,x)).  Also C(V) = 2 - H(row) for the symmetric channel."""
from fractions import Fraction as F
import math
row = [F(16, 25), F(4, 25), F(1, 25), F(4, 25)]
V = lambda y, x: row[(y - x) % 4]
ok = True
for x in range(4):
    for xp in range(4):
        if xp == x: continue
        for y in range(4):
            # support pairs (Y_V, Y_s): (y, y) trivially equal; (y, x): need ratio at x >= ratio at y
            if V(x, x)/V(x, xp) < V(y, x)/V(y, xp): ok = False; print("violation", x, xp, y)
print("coupling criterion holds for all (x, x', y):", ok)
H = -sum(float(p)*math.log2(float(p)) for p in row)
print(f"C(V) = 2 - H(16,4,1,4)/25 = {2 - H:.6f} bits")
