"""Uniform Berger-Tung sum-rate gap for DSBS(p) (attempt 2026-12-08-claude-opus-5-5-uniform-sumrate-gap).

1. Rigorous partition bound: g(p) = 2p(1-p)(1-2p) log2((1-p)/p) <= 1/2 on (0, 1/2).
   On [a,b] each factor is monotone (p up; 1-p, 1-2p, log((1-p)/p) down), so
   g(p) <= 2 b (1-a)(1-2a) log2((1-a)/a). We check this upper bound < 1/2 - 1e-6 on a
   partition of [1e-4, 1/2] with exact rational endpoints; on (0, 1e-4], g <= 2p log2(1/p) <= 0.0027.
   Floating error in log2 is ~1e-15, far below the 1e-6 margin.
2. Random check of the case analysis: min over the explicit BT schemes minus the
   lower bound L never exceeds Gamma(p) = max(min(h, 1-h), min(g, 1-h)).
3. Table of Gamma(p) and the bound's sup (= 1/2 bit, attained where h(p)=1/2).
"""
import math, random
from fractions import Fraction as F

def h(x):
    return 0.0 if x <= 0 or x >= 1 else -x*math.log2(x) - (1-x)*math.log2(1-x)
cv = lambda a, b: a + b - 2*a*b
g = lambda p: 2*p*(1-p)*(1-2*p)*math.log2((1-p)/p)

# 1. partition certificate
pts = [F(1, 10000)] + [F(k, 20000) for k in range(3, 10001)]  # 1.5e-4 ... 0.5
assert pts[-1] == F(1, 2)
worst = 0.0
for a, b in zip(pts[:-1], pts[1:]):
    ub = 2*float(b)*float(1-a)*float(1-2*a)*math.log2(float((1-a)/a))
    worst = max(worst, ub)
assert worst < 0.5 - 1e-6, worst
# tail (0, 1e-4]: g <= 2p log2(1/p), increasing on (0, 1/e)
tail = 2*1e-4*math.log2(1e4)
assert tail < 0.5
print(f"partition upper bound on g over [1e-4,1/2]: {worst:.6f} (< 1/2); tail bound {tail:.5f}")

# 2. random check of case analysis
def L(p, D1, D2):
    return max(1 - h(min(D1, D2)), 1 + h(p) - h(D1) - h(D2))
def best_scheme(p, D1, D2):
    if D1 > D2: D1, D2 = D2, D1
    cands = [1 + h(cv(cv(p, D1), D2)) - h(D1) - h(D2)]          # independent BSC quantizers
    if D2 >= cv(D1, p): cands.append(1 - h(D1))                    # one encoder at D1
    elif D2 >= p: cands.append(1 - h((D2 - p)/(1 - 2*p)))          # one encoder at D'
    return min(cands)
def Gamma(p):
    return max(min(h(p), 1 - h(p)), min(g(p), 1 - h(p)))
random.seed(1)
mx = 0.0
for _ in range(200000):
    p = random.uniform(1e-4, 0.5 - 1e-4)
    D1, D2 = random.uniform(0, 0.5), random.uniform(0, 0.5)
    if random.random() < 0.3: D1, D2 = D1*p, D2*p   # oversample the fine regime
    gap = best_scheme(p, D1, D2) - L(p, D1, D2)
    assert -1e-12 <= gap <= Gamma(p) + 1e-12, (p, D1, D2, gap, Gamma(p))
    mx = max(mx, gap)
print(f"random check OK; largest observed gap {mx:.4f} bit")

# 3. table
print(" p      h(p)    g(p)    1-h(p)  Gamma(p)  sup_D gap (grid)")
for p in [0.001, 0.01, 0.05, 0.1, 0.11, 0.15, 0.2, 0.3, 0.4, 0.45]:
    grid = [i/400 for i in range(201)]
    sup = max(best_scheme(p, a, b) - L(p, a, b) for a in grid for b in grid)
    print(f"{p:<6} {h(p):.4f}  {g(p):.4f}  {1-h(p):.4f}  {Gamma(p):.4f}    {sup:.4f}")
print("ALL OK")
