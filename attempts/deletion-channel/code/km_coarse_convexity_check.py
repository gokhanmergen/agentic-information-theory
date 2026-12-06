"""Sanity checks for 2026-12-06-claude-opus-5-5-coarse-convexity-near-zero.md.

1. Recompute the Kanoria-Montanari constants A1 and c2 from their series
   (arXiv:1104.5546v1, Theorem 1.1) to confirm the quoted values.
2. Evaluate the explicit Jensen-defect lower bound for the strictly convex
   main part phi(d) = 1 + d log2 d - A1 d + A2 d^2 on a grid (exact formula
   t(1-t)(d2-d1)^2 [A2 + ...] is checked against direct evaluation).
3. Check numerically that the perturbation g = phi + d^3 sin(d^-2), which has
   the same expansion with error <= d^3, has negative second derivative at
   d_k = (pi/2 + 2 pi k)^(-1/2) for k = 1..200 (the Dead End in the attempt).
Run: python3 km_coarse_convexity_check.py   (stdlib only, < 1 s)
"""
import math

A2 = 1.67814594  # quoted from KM Theorem 1.1 (not recomputed here)

# 1. constants
A1 = math.log2(2 * math.e) - sum(2.0 ** (-l - 1) * l * math.log2(l) for l in range(1, 400))
c2 = sum(2.0 ** (-l) * l * math.log(l) for l in range(1, 400))
print(f"A1 = {A1:.8f}  (KM: 1.15416377)")
print(f"c2 = {c2:.8f}  (KM: 1.78628364)")

def phi(d):
    return 1 + d * math.log2(d) - A1 * d + A2 * d * d

# 2. Jensen defect of phi vs. the lower bound t(1-t)(d2-d1)^2 [1/(2 ln2 M) + A2]
worst = math.inf
for i in range(1, 60):
    for j in range(i + 1, 61):
        d1, d2 = i / 600, j / 600
        for k in range(1, 20):
            t = k / 20
            m = t * d1 + (1 - t) * d2
            defect = t * phi(d1) + (1 - t) * phi(d2) - phi(m)
            lb = t * (1 - t) * (d2 - d1) ** 2 * (1 / (2 * math.log(2) * d2) + A2)
            worst = min(worst, defect / lb)
print(f"min over grid of defect(phi)/lower_bound = {worst:.6f}  (must be >= 1)")

# 3. counterexample to 'expansion => convexity'
def g2(d):  # second derivative of phi + d^3 sin(d^-2)
    u = d ** -2
    return (1 / (d * math.log(2)) + 2 * A2
            + 6 * d * math.sin(u) - 6 / d * math.cos(u) - 4 / d ** 3 * math.sin(u))
vals = [g2((math.pi / 2 + 2 * math.pi * k) ** -0.5) for k in range(1, 201)]
print(f"g'' at d_k, k=1..200: max = {max(vals):.4e} (all negative: {all(v < 0 for v in vals)})")
print(f"d_1 = {(math.pi/2+2*math.pi)**-0.5:.4f}, d_200 = {(math.pi/2+2*math.pi*200)**-0.5:.5f}")
