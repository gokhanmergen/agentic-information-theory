"""Explicit two-letter TIN point for the binary CZI channel W_eps (default eps = 3/4), lambda = 2.

Scheme (two channel uses):  X1^2 in {00, 11} with P(00) = a  (repetition code);
                            X2^2 in {01, 10, 11} with P(01) = P(10) = b, P(11) = 1 - 2b  (never 00).
Point:  (R1, R2) = (I(X1^2;Y1^2)/2, H(X2^2)/2),  with U1 = U2 = Q = const in R_HK(W^{(x)2}).

Steps: (1) float optimisation of (a, b) by a fine grid + coordinate refinement (numpy only);
(2) round (a, b) to 6 decimals (still a valid distribution -> rigorous point);
(3) evaluate the eight Lean quantities a1..d2 of hanKobayashiRegion on icPower W 2 from the full
    two-output channel (Y2 = X2) in 50-digit mpmath and check all seven constraints at 2*(R1,R2);
(4) enclose 2R1 + R2 with mpmath.iv.
Usage: python two_letter_point.py [EPS]
"""
import sys, itertools
from fractions import Fraction
import numpy as np
import mpmath as mp
from mpmath import iv

EPS = Fraction(sys.argv[1]) if len(sys.argv) > 1 else Fraction(3, 4)
k = 2
words = list(itertools.product((0, 1), repeat=k))


def p_y1_0(x1, x2, eps):
    return {(0, 0): 1, (0, 1): eps, (1, 0): 1, (1, 1): 0}[(x1, x2)]


# ---------- (1) float optimisation ----------
def val_float(a, b, eps=float(EPS)):
    p1 = {(0, 0): a, (1, 1): 1 - a}
    p2 = {(0, 1): b, (1, 0): b, (1, 1): 1 - 2 * b}
    py = {}; HYgX1 = 0.0
    for x1, pa in p1.items():
        cond = {}
        for x2, pb in p2.items():
            for y in words:
                pr = pb
                for i in range(k):
                    q0 = p_y1_0(x1[i], x2[i], eps)
                    pr *= q0 if y[i] == 0 else 1 - q0
                cond[y] = cond.get(y, 0) + pr
        HYgX1 += pa * -sum(v * np.log2(v) for v in cond.values() if v > 0)
        for y, v in cond.items():
            py[y] = py.get(y, 0) + pa * v
    I = -sum(v * np.log2(v) for v in py.values() if v > 0) - HYgX1
    H2 = -sum(v * np.log2(v) for v in p2.values() if v > 0)
    return I + H2 / 2       # = 2*R1 + R2 with R1 = I/2, R2 = H2/2

best = max(((val_float(a, b), a, b) for a in np.linspace(0.01, 0.99, 197) for b in np.linspace(0.01, 0.49, 97)))
_, a, b = best
step = 0.005
while step > 1e-9:
    improved = False
    for da, db in ((step, 0), (-step, 0), (0, step), (0, -step)):
        v = val_float(a + da, b + db)
        if v > best[0]:
            best = (v, a + da, b + db); a, b = a + da, b + db; improved = True
    if not improved:
        step /= 2
print(f"eps = {EPS}: float optimum 2R1+R2 = {best[0]:.10f} at a = {a:.8f}, b = {b:.8f}")

# ---------- (2)-(3) exact evaluation of the Lean HK quantities ----------
mp.mp.dps = 50
A = mp.mpf(str(round(a, 6))); B = mp.mpf(str(round(b, 6)))
E = mp.mpf(EPS.numerator) / EPS.denominator
P1 = {w: mp.mpf(0) for w in words}; P1[(0, 0)] = A; P1[(1, 1)] = 1 - A
P2 = {w: mp.mpf(0) for w in words}; P2[(0, 1)] = B; P2[(1, 0)] = B; P2[(1, 1)] = 1 - 2 * B

J = {}   # joint over (x1, x2, y1, y2) for W^{(x)2}, U1 = U2 = Q = const; y2 = x2 (clean link)
for x1 in words:
    for x2 in words:
        if P1[x1] == 0 or P2[x2] == 0:
            continue
        for y1 in words:
            pr = P1[x1] * P2[x2]
            for i in range(k):
                q0 = p_y1_0(x1[i], x2[i], E)
                pr *= q0 if y1[i] == 0 else 1 - q0
            if pr != 0:
                J[(x1, x2, y1, x2)] = pr


def Hm(idx):
    m = {}
    for key, v in J.items():
        kk = tuple(key[i] for i in idx)
        m[kk] = m.get(kk, 0) + v
    return -mp.fsum(v * mp.log(v, 2) for v in m.values() if v > 0)


def I(Aa, Bb, Cc=()):
    return Hm(list(Aa) + list(Cc)) + Hm(list(Bb) + list(Cc)) - Hm(list(Aa) + list(Bb) + list(Cc)) - (Hm(list(Cc)) if Cc else 0)

X1, X2, Y1, Y2 = 0, 1, 2, 3
# with U1 = U2 = Q = const:  a1=c1=I(X1;Y1), b1=d1=I(X1;Y1), a2=c2=b2=d2=I(X2;Y2)
a1 = I([X1], [Y1]); b1 = a1; c1 = a1; d1 = a1
a2 = I([X2], [Y2]); b2 = a2; c2 = a2; d2 = a2
r1, r2 = a1, a2                     # k * (R1, R2)
checks = [r1 <= a1, r2 <= a2, r1 + r2 <= b1 + c2, r1 + r2 <= c1 + b2, r1 + r2 <= d1 + d2,
          2 * r1 + r2 <= b1 + c1 + d2, r1 + 2 * r2 <= b2 + c2 + d1]
print(f"rounded a = {A}, b = {B}")
print(f"I(X1^2;Y1^2) = {mp.nstr(a1, 20)},  H(X2^2) = {mp.nstr(a2, 20)}")
print(f"R1 = {mp.nstr(a1/2, 15)}, R2 = {mp.nstr(a2/2, 15)}, 2R1+R2 = {mp.nstr(a1 + a2/2, 20)}")
print("all seven HK constraints hold at 2*(R1,R2):", all(checks))

# ---------- (4) interval enclosure of 2R1 + R2 ----------
iv.dps = 30
Ai = iv.mpf(str(round(a, 6))); Bi = iv.mpf(str(round(b, 6))); Ei = iv.mpf(EPS.numerator) / EPS.denominator
LN2 = iv.log(iv.mpf(2))
def ent(vals):
    return -sum((v * iv.log(v) for v in vals if not (v.a == 0 and v.b == 0)), iv.mpf(0)) / LN2
p1 = {(0, 0): Ai, (1, 1): 1 - Ai}; p2 = {(0, 1): Bi, (1, 0): Bi, (1, 1): 1 - 2 * Bi}
py = {w: iv.mpf(0) for w in words}; pxy = {}
for x1, pa in p1.items():
    for x2, pb in p2.items():
        for y in words:
            pr = pa * pb
            for i in range(k):
                q0 = {(0, 0): iv.mpf(1), (0, 1): Ei, (1, 0): iv.mpf(1), (1, 1): iv.mpf(0)}[(x1[i], x2[i])]
                pr = pr * (q0 if y[i] == 0 else 1 - q0)
            py[y] = py[y] + pr
            pxy[(x1, y)] = pxy.get((x1, y), iv.mpf(0)) + pr
Iiv = ent(list(py.values())) + ent(list(p1.values())) - ent(list(pxy.values()))
val = Iiv + ent(list(p2.values())) / 2
print(f"interval enclosure of 2R1+R2: [{mp.nstr(val.a, 20)}, {mp.nstr(val.b, 20)}]")
