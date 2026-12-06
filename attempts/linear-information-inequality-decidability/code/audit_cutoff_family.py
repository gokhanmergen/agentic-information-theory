"""Audit of 2026-12-03-codex-next-entropy.md: integer vector h*, functionals J and P, Shannon validity,
and the stationary-point example on support {00,01,10}."""
import itertools, math
from fractions import Fraction
h = [0,23,23,44,23,31,36,44,23,36,31,44,43,44,44,44]   # mask bit0=i, bit1=j, bit2=k, bit3=l
i, j, k, l = 1, 2, 4, 8
H = lambda m: h[m]
I = lambda a, b, c=0: H(a|c) + H(b|c) - H(a|b|c) - H(c)
J = I(k, l, i) + I(k, l, j) + I(i, j) - I(k, l)
tight = sum(H(15) - H(15 & ~a) for a in (i, j, k, l))
P = tight + I(i, j, k) + I(i, j, l) + I(k, l, i) + I(k, l, j) + I(k, l, i | j)
print("J(h*) =", J, " P(h*) =", P, " h*([4]) =", H(15), " 88J+88kP+H =", 88*J + H(15))
# elemental Shannon inequalities
bad = []
for a in range(4):
    m = 15 & ~(1 << a)
    if H(15) - H(m) < 0: bad.append(("mono", a))
for a, b in itertools.combinations(range(4), 2):
    rest = [c for c in range(4) if c not in (a, b)]
    for r in range(len(rest) + 1):
        for K in itertools.combinations(rest, r):
            Km = sum(1 << c for c in K)
            if I(1 << a, 1 << b, Km) < 0: bad.append((a, b, K))
print("Shannon violations:", bad)
# Ingleton (for interest): I(i;j) <= I(i;j|k)+I(i;j|l)+I(k;l)
print("Ingleton_ij slack:", I(i,j,k)+I(i,j,l)+I(k,l)-I(i,j))
# stationary example
u = (5 - math.sqrt(5)) / 10
p = [1 - 2*u, u, u]   # 00, 01, 10
HX = -sum(t*math.log2(t) for t in (p[0]+p[1], p[2])); HY = -sum(t*math.log2(t) for t in (p[0]+p[2], p[1]))
HXY = -sum(t*math.log2(t) for t in p)
F = HX + HY - 2*HXY
print("F at u* =", F, " claimed", -math.log2((3+math.sqrt(5))/2))
best = min((lambda q: (-sum(t*math.log2(t) for t in (q[0]+q[1], q[2])) - sum(t*math.log2(t) for t in (q[0]+q[2], q[1])) + 2*sum(t*math.log2(t) for t in q)))((1-a-b, a, b))
           for a in [x/400 for x in range(1, 400)] for b in [y/400 for y in range(1, 400)] if a + b < 1)
print("grid min of F on the face:", best)
