"""Interval-arithmetic (python-flint arb) certificate at the rational source
   P0 = (t00, t01, t10, t11) = (1, 95, 60, 44)/200:
   (i)  P0 lies in Tsujino-Watanabe region (6) (SW region not optimal);
   (ii) 2H(Z) < H(X,Y)  (KM beats SW at P0);
   (iii) the 3-letter Ahlswede-Han sum-rate with U_i = X_i^X_{i+1}, V_i = Y_i^Y_{i+1}
         (Kakishima-Watanabe auxiliaries), S3 = (1/3)[H(U,V) + 2 H(Z^3|U,V)],
         satisfies S3 < 2H(Z).
   Hence R*_sum(P0) <= S3 < min(H(X,Y), 2H(Z)), rigorously (given AH achievability)."""
import itertools
from fractions import Fraction as F
from collections import defaultdict
from flint import arb, ctx
ctx.prec = 200

W = (1, 95, 60, 44)
tot = sum(W)
th = {(0, 0): F(W[0], tot), (0, 1): F(W[1], tot), (1, 0): F(W[2], tot), (1, 1): F(W[3], tot)}

def Hexact(probs):
    """Entropy (bits) of a list of exact rationals, as an arb ball."""
    s = arb(0)
    for p in probs:
        if p > 0:
            a = arb(p.numerator) / p.denominator
            s -= a * a.log()
    return s / arb(2).log()

t00, t01, t10, t11 = th[0, 0], th[0, 1], th[1, 0], th[1, 1]
assert (t00 - t10) * (t01 - t11) < 0 and (t00 - t01) * (t10 - t11) < 0   # (i), exact rationals
Hxy = Hexact(list(th.values()))
Hz = Hexact([t00 + t11, t01 + t10])
KM = 2 * Hz
print("H(X,Y) =", Hxy.str(15)); print("2H(Z)  =", KM.str(15))
assert (Hxy - KM) > 0                                                      # (ii)

m = 3
Puv = defaultdict(F); Puvz = defaultdict(F)
for x in itertools.product((0, 1), repeat=m):
    for y in itertools.product((0, 1), repeat=m):
        p = F(1)
        for a, b in zip(x, y):
            p *= th[a, b]
        u = tuple(x[i] ^ x[i + 1] for i in range(m - 1))
        v = tuple(y[i] ^ y[i + 1] for i in range(m - 1))
        z = tuple(a ^ b for a, b in zip(x, y))
        Puv[u, v] += p; Puvz[u, v, z] += p
assert sum(Puv.values()) == 1
Huv = Hexact(list(Puv.values())); Huvz = Hexact(list(Puvz.values()))
S3 = (Huv + 2 * (Huvz - Huv)) / m
print("S3     =", S3.str(15))
print("2H(Z) - S3 =", (KM - S3).str(10))
assert (KM - S3) > 0                                                       # (iii)
print("CERTIFIED: R*(P0) <= S3 < 2H(Z) < H(X,Y) at P0 = (1,95,60,44)/200")
