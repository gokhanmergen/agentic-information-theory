"""Time-sharing inner bound for the Korner-Marton state channel W_q
(attempt 2026-12-07-claude-opus-5-5-km-state-exact-regions.md).
Achievable corner points (R1, R2, r):
  DF at observer 2:          (0, c, c),  c = 1 - h(q)
  nested scheme, full rate:  (F(u), 1 + F(u) - u, 1), u = h(D), F(u) = h(q * D), D in [0, 1/2]
  (u = 1 is S-forwarding (1,1,1); u = 0 is the Korner-Marton endpoint (h, 1+h, 1)),
plus the origin and free disposal of link rate. The LP below maximizes the mixed rate.
Every LP column is an achievable point, so the LP value is an achievable rate (up to float error)."""
import numpy as np
from scipy.optimize import linprog
h = lambda x: 0.0 if x <= 0 or x >= 1 else -x*np.log2(x) - (1-x)*np.log2(1-x)
q = 1/16; c = 1 - h(q)
Ds = np.linspace(0, 0.5, 2001)
pts = [(0, 0, 0), (0, c, c)] + [(h(q+(1-2*q)*D), 1 + h(q+(1-2*q)*D) - h(D), 1) for D in Ds]
pts = np.array(pts)
def env(R1, R2, verbose=False):
    res = linprog(-pts[:, 2], A_ub=np.vstack([pts[:, 0], pts[:, 1]]), b_ub=[R1, R2],
                  A_eq=np.ones((1, len(pts))), b_eq=[1], bounds=(0, None), method='highs')
    if verbose:
        for i in np.nonzero(res.x > 1e-9)[0]:
            print(f"    weight {res.x[i]:.5f} on point (R1,R2,r) = ({pts[i,0]:.5f}, {pts[i,1]:.5f}, {pts[i,2]:.5f})")
    return -res.fun
def nested(R1, R2):
    return max([min(1, R2 - h(q+(1-2*q)*D) + h(D)) for D in Ds if h(q+(1-2*q)*D) <= R1] + [0])
print(f"q = {q}, h(q) = {h(q):.6f}, c = 1 - h(q) = {c:.6f}")
print("(R1, R2): nested-only | DF-only | time-sharing envelope | cut-set min(1, R2, c+R1)")
for R1, R2 in [(0.5, 1), (0.35, 1), (0.7, 1), (0.9, 1), (0.2, 1), (0.5, 0.5), (0.5, 0.8), (0.1, 0.9)]:
    print(f"  ({R1}, {R2}): {nested(R1, R2):.5f} | {min(R2, c):.5f} | {env(R1, R2):.5f} | {min(1, R2, c + R1):.5f}")
print("optimal mixture at (1/2, 1):"); env(0.5, 1, True)
print("region I check, C = R2 on R2 <= c + h(q) R1:")
for R1 in [0.1, 0.5, 0.9]:
    R2 = c + h(q)*R1; print(f"  R1={R1}: R2={R2:.5f}, envelope={env(R1, R2):.5f}")
print("region II check, C = c + R1 on R1 <= h(q), R2 >= c + 2 R1:")
for R1 in [0.1, 0.2, 0.3]:
    R2 = c + 2*R1; print(f"  R1={R1}: R2={R2:.5f}, envelope={env(R1, R2):.5f}, c+R1={c+R1:.5f}")
print("explicit two-point mixture at (1/2, 1): weight lam on DF, 1-lam on nested point with distortion D")
best = None
for D in np.linspace(0.001, 0.499, 4981):
    F = h(q+(1-2*q)*D); u = h(D)
    lam = max(0.0, 1 - 0.5/F, (F - u)/((1 + F - u) - c))
    r = lam*c + (1 - lam)
    if best is None or r > best[0]: best = (r, D, lam, F, u)
r, D, lam, F, u = best
print(f"  D = {D:.4f}, u = h(D) = {u:.5f}, F(u) = {F:.5f}, lam = {lam:.5f}: "
      f"R1 = {(1-lam)*F:.5f}, R2 = {lam*c + (1-lam)*(1+F-u):.5f}, rate = {r:.5f}")
