"""Best two-letter TIN point found for a binary CZI channel W (Y2 = X2), certified by exact
re-evaluation.  W is the NXY 2x2 matrix [[P(Y1=0|0,0), P(Y1=0|0,1)], [P(Y1=0|1,0), P(Y1=0|1,1)]].

(1) float search: max over p(x1^2), p(x2^2) (4-point simplices, softmax, L-BFGS, fixed seed 0,
    40 random starts + 2 structured starts) of (1/2)[lam I(X1^2;Y1^2) + H(X2^2)];
(2) the optimiser's distributions are rounded to 6 decimals (last entry = 1 - sum of the others),
    which is still a probability distribution, so the value at the rounded point is a rigorous
    point of HK^(2) (U1 = U2 = Q = const);
(3) that value is enclosed with mpmath.iv (30 digits).
Needs numpy, scipy (search) and mpmath (enclosure): run with an interpreter that has all three,
or pass --dist "p1_00,p1_01,p1_10,p1_11;p2_00,p2_01,p2_10,p2_11" to skip the search (mpmath only).
Usage: python two_letter_general.py AL BE GA DE LAM [--dist "..."]
"""
import sys, itertools
from fractions import Fraction

args = [a for a in sys.argv[1:] if not a.startswith("--")]
FR = [Fraction(a) for a in args[:5]]
words = list(itertools.product((0, 1), repeat=2))
dist_arg = None
if "--dist" in sys.argv:
    dist_arg = sys.argv[sys.argv.index("--dist") + 1]

if dist_arg is None:
    import numpy as np
    from scipy.optimize import minimize
    al, be, ga, de, lam = (float(x) for x in FR)
    P0 = {(0, 0): al, (0, 1): be, (1, 0): ga, (1, 1): de}
    M = np.zeros((4, 4, 4))
    for a, x1 in enumerate(words):
        for b, x2 in enumerate(words):
            for c, y in enumerate(words):
                pr = 1.0
                for i in range(2):
                    q0 = P0[(x1[i], x2[i])]; pr *= q0 if y[i] == 0 else 1 - q0
                M[a, b, c] = pr
    def Hs(p):
        p = p[p > 1e-300]; return float(-(p * np.log2(p)).sum())
    def val(p1, p2):
        J = p1[:, None, None] * p2[None, :, None] * M
        I = Hs(J.sum((0, 1))) + Hs(p1) - Hs(J.sum(1).ravel())
        return (lam * I + Hs(p2)) / 2
    def sm(v):
        v = v - v.max(); e = np.exp(v); return e / e.sum()
    rng = np.random.default_rng(0)
    inits = [rng.normal(scale=2, size=8) for _ in range(40)]
    inits.append(np.array([0, -20, -20, 0, -20, 0, 0, 0.0]))      # repetition X1, X2 != 00
    inits.append(np.array([0, -20, -20, 0, 0, 0, 0, 0.0]))
    best = (-1, None)
    for z0 in inits:
        r = minimize(lambda z: -val(sm(z[:4]), sm(z[4:])), z0, method="L-BFGS-B", options=dict(maxiter=5000))
        if -r.fun > best[0]:
            best = (-r.fun, r.x)
    p1, p2 = sm(best[1][:4]), sm(best[1][4:])
    print(f"float optimum: {best[0]:.9f}")
    def rnd(p):
        r = [Fraction(round(float(x), 6)).limit_denominator(10 ** 6) for x in p[:-1]]
        return r + [1 - sum(r)]
    D1, D2 = rnd(p1), rnd(p2)
else:
    s1, s2 = dist_arg.split(";")
    D1 = [Fraction(x) for x in s1.split(",")]; D2 = [Fraction(x) for x in s2.split(",")]
    assert sum(D1) == 1 and sum(D2) == 1

assert all(x >= 0 for x in D1 + D2), "rounding produced a negative entry"
print('--dist "' + ",".join(str(x) for x in D1) + ";" + ",".join(str(x) for x in D2) + '"')
try:
    from mpmath import iv
except ImportError:
    sys.exit("mpmath not available: re-run with the --dist string above under an interpreter with mpmath")
iv.dps = 30
LN2 = iv.log(iv.mpf(2))
def ivf(x):
    return iv.mpf(x.numerator) / x.denominator
AL, BE, GA, DE, LAM = (ivf(x) for x in FR)
Q0 = {(0, 0): AL, (0, 1): BE, (1, 0): GA, (1, 1): DE}
def ent(vals):
    s = iv.mpf(0)
    for v in vals:
        if v.a == 0 and v.b == 0:
            continue
        s = s + v * iv.log(v)
    return -s / LN2
p1 = [ivf(x) for x in D1]; p2 = [ivf(x) for x in D2]
py = [iv.mpf(0)] * 4; pxy = {}
for a, x1 in enumerate(words):
    for b, x2 in enumerate(words):
        for c, y in enumerate(words):
            pr = p1[a] * p2[b]
            for i in range(2):
                q0 = Q0[(x1[i], x2[i])]; pr = pr * (q0 if y[i] == 0 else 1 - q0)
            py[c] = py[c] + pr
            pxy[(a, c)] = pxy.get((a, c), iv.mpf(0)) + pr
I = ent(py) + ent(p1) - ent(list(pxy.values()))
H2 = ent(p2)
val = (LAM * I + H2) / 2
print("p(x1^2) [00,01,10,11] =", [str(x) for x in D1])
print("p(x2^2) [00,01,10,11] =", [str(x) for x in D2])
print(f"R1 = I/2 in {I / 2},  R2 = H/2 in {H2 / 2}")
print(f"lam*R1 + R2 in {val}")
