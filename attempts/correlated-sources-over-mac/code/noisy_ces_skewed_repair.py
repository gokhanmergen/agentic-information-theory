"""Skewed-input repair for the modified noisy Cover-El Gamal-Salehi family
(attempt 2026-12-08-claude-opus-5-5-skewed-repair.md).

Instance: (U,V) uniform on {00,01,11}.  W_e: inputs 00,01,11 send the sum s=x1+x2 through the
ternary symmetric channel with rows (1-e,e/2,e/2) (1-e at position s); input 10 gives a uniform
ternary output.  H = log2 3, C_e = H - H(1-e,e/2,e/2), delta_e = H - C_e = H(UV|Y1).

Part 1 (Decimal, 60 digits; exact rational inputs): closed-form achievable ratio with the
  reflection-symmetric product repair input P(X1=1)=1/3, P(X2=1)=2/3:
     I_e   = h3(13/27 - 2e/9) - H + (8/9) C_e,   h3(x) = H(x,(1-x)/2,(1-x)/2)
     lower = I_e / (I_e + delta_e)                  (new)
     old   = 3C_e/(4H - C_e)                        (fair inputs, 2026-12-06 review)
     cut   = C_e / H
  and checks the closed form against a direct 4-cell computation.
Part 2 (float, numpy+scipy): best product input (a,b) and best time-shared symmetric pentagon,
  plus state-dependent repair p(x1|u)p(x2|v) at e=0 (decoder knows the reused source letter).
Decimal ln is correctly rounded; all printed margins exceed 1e-6, far above the ~1e-55
accumulated rounding error, so the Part 1 inequalities are certified."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 60
LN2 = D(2).ln()
def lg(x): return D(x).ln() / LN2
def ent(ps):
    return sum((-D(p.numerator) / D(p.denominator) * lg(D(p.numerator) / D(p.denominator))
                for p in ps if p > 0), D(0))
H = lg(3)
def row(e, x1, x2):
    if (x1, x2) == (1, 0): return [F(1, 3)] * 3
    r = [e / 2] * 3; r[x1 + x2] = 1 - e; return r
def direct(e, a, b):
    px1 = [1 - a, a]; px2 = [1 - b, b]
    PY = [sum(px1[i] * px2[j] * row(e, i, j)[y] for i in (0, 1) for j in (0, 1)) for y in range(3)]
    HYX = sum((D((px1[i] * px2[j]).numerator) / D((px1[i] * px2[j]).denominator) * ent(row(e, i, j))
               for i in (0, 1) for j in (0, 1)), D(0))
    return ent(PY) - HYX
def h3(x): return ent([x, (1 - x) / 2, (1 - x) / 2])
print("Part 1: certified closed form (a,b)=(1/3,2/3)")
print(f"{'e':>8} {'C_e':>12} {'I_e':>12} {'0.75C_e':>12} {'old lower':>12} {'new lower':>12} {'cut':>12} {'gap closed':>10}")
for e in [F(1, 10000), F(1, 1000), F(1, 100), F(1, 20), F(1, 10), F(1, 5), F(1, 3), F(1, 2), F(13, 20)]:
    Ce = H - ent([1 - e, e / 2, e / 2]); de = H - Ce
    Ie = h3(F(13, 27) - 2 * e / 9) - H + D(8) / D(9) * Ce
    assert abs(Ie - direct(e, F(1, 3), F(2, 3))) < D(10) ** -50
    old = 3 * Ce / (4 * H - Ce); new = Ie / (Ie + de); cut = Ce / H
    assert Ie - D(3) / D(4) * Ce > D(10) ** -6 and new - old > D(10) ** -6 and cut - new > D(10) ** -6
    print(f"{float(e):8.4g} {float(Ce):12.8f} {float(Ie):12.8f} {float(D(3)/D(4)*Ce):12.8f} "
          f"{float(old):12.8f} {float(new):12.8f} {float(cut):12.8f} {float((new-old)/(cut-old)):10.3f}")
I0 = h3(F(13, 27)) - H / 9
print(f"e->0 loss coefficient: old upper 4/(3H) = {float(4/(3*H)):.6f}; new upper 1/I_0 = {float(1/I0):.6f}"
      f" (I_0 = h3(13/27) - H/9 = {float(I0):.8f}); cut lower 1/H = {float(1/H):.6f}")

try:
    import numpy as np
    from scipy.optimize import minimize
except ImportError:
    raise SystemExit("Part 2 needs numpy+scipy")
Hf = np.log2(3)
def Hb(p):
    p = np.asarray(p, float); p = p[p > 1e-300]; return -np.sum(p * np.log2(p))
def Wf(e, x1, x2):
    if (x1, x2) == (1, 0): return np.ones(3) / 3
    r = np.full(3, e / 2); r[x1 + x2] = 1 - e; return r
def infos(e, a, b):
    px1 = [1 - a, a]; px2 = [1 - b, b]
    PY = sum(px1[i] * px2[j] * Wf(e, i, j) for i in (0, 1) for j in (0, 1))
    HYX = sum(px1[i] * px2[j] * Hb(Wf(e, i, j)) for i in (0, 1) for j in (0, 1))
    I1 = sum(px2[j] * (Hb(sum(px1[i] * Wf(e, i, j) for i in (0, 1))) - sum(px1[i] * Hb(Wf(e, i, j)) for i in (0, 1))) for j in (0, 1))
    I2 = sum(px1[i] * (Hb(sum(px2[j] * Wf(e, i, j) for j in (0, 1))) - sum(px2[j] * Hb(Wf(e, i, j)) for j in (0, 1))) for i in (0, 1))
    return Hb(PY) - HYX, I1, I2
print("\nPart 2: optimised product repair input (float)")
for e in [0.0, 1e-4, 1e-3, 0.01, 0.05, 0.1, 0.2, 1/3, 0.5]:
    Ce = Hf - Hb([1 - e, e / 2, e / 2]); de = Hf - Ce
    f = lambda z: -infos(e, 1 / (1 + np.exp(-z[0])), 1 / (1 + np.exp(-z[1])))[0]
    r = min((minimize(f, z0, method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-14}) for z0 in
             ([-0.7, 0.7], [0, 0], [-1, 1], [-0.5, 0.9])), key=lambda r: r.fun)
    a, b = 1 / (1 + np.exp(-r.x))
    Is, I1, I2 = infos(e, a, b)
    print(f"e={e:8.4g}  a*={a:.5f} b*={b:.5f}  Is*={Is:.6f}  I1={I1:.6f} I2={I2:.6f}  lower*={Is/(Is+de):.6f}  cut={Ce/Hf:.6f}")
# state-dependent repair at e=0: X1 ~ p(.|u), X2 ~ p(.|v), decoder knows (u,v)
def srate(z, e=0.0):
    q = 1 / (1 + np.exp(-np.asarray(z))); A = q[:2]; B = q[2:]
    tot = 0
    for (u, v) in [(0, 0), (0, 1), (1, 1)]:
        px1 = [1 - A[u], A[u]]; px2 = [1 - B[v], B[v]]
        PY = sum(px1[i] * px2[j] * Wf(e, i, j) for i in (0, 1) for j in (0, 1))
        tot += (Hb(PY) - sum(px1[i] * px2[j] * Hb(Wf(e, i, j)) for i in (0, 1) for j in (0, 1))) / 3
    return tot
rng = np.random.default_rng(0)
best = max((minimize(lambda z: -srate(z), rng.normal(size=4) * 3, method='Nelder-Mead',
                     options={'maxiter': 4000, 'xatol': 1e-10, 'fatol': 1e-13}) for _ in range(100)), key=lambda r: -r.fun)
print(f"e=0 state-dependent repair optimum {-best.fun:.8f} at p(X1=1|u)={1/(1+np.exp(-best.x[:2]))}, "
      f"p(X2=1|v)={1/(1+np.exp(-best.x[2:]))} (compare the e=0 product optimum Is* above)")
