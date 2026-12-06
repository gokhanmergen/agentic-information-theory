"""Ball-arithmetic (python-flint arb, 200 bits) certificate at the rational source
   P1 = (t00, t01, t10, t11) = (22385, 34262, 43328, 25) / 100000:
   the 2-letter Ahlswede-Han code with U = f(X1,X2), V = f(Y1,Y2),
   f-cells {00,11} | {10} | {01}  (merge ONE complementary pair; not linear),
   has per-letter sum-rate R2 = (1/2)[2H(Z^2,U,V) - H(U,V)] strictly below
   H(X,Y) (SW), 2H(Z) (KM), and the Kakishima-Watanabe m-letter value KW_m for
   every 2 <= m <= 8 (exact enumeration of the 4^m-point joint law).
   Run with python3 -I from this directory, or as python3 certify_refined2.py."""
import itertools
from fractions import Fraction as F
from collections import defaultdict
from flint import arb, ctx
ctx.prec = 200

W = (22385, 34262, 43328, 25)
tot = sum(W)
th = {(0, 0): F(W[0], tot), (0, 1): F(W[1], tot), (1, 0): F(W[2], tot), (1, 1): F(W[3], tot)}
LN2 = arb(2).log()


def Hx(probs):
    s = arb(0)
    for p in probs:
        if p > 0:
            a = arb(p.numerator) / p.denominator
            s -= a * a.log()
    return s / LN2


def ah_rate(m, f, g):
    Puv = defaultdict(F); Puvz = defaultdict(F)
    for x in itertools.product((0, 1), repeat=m):
        for y in itertools.product((0, 1), repeat=m):
            p = F(1)
            for a, b in zip(x, y):
                p *= th[a, b]
            u, v = f(x), g(y)
            z = tuple(a ^ b for a, b in zip(x, y))
            Puv[u, v] += p; Puvz[u, v, z] += p
    assert sum(Puv.values()) == 1
    return (2 * Hx(list(Puvz.values())) - Hx(list(Puv.values()))) / m


refined = lambda x: ("eq",) if x[0] == x[1] else x     # {00,11} merged; 10, 01 singletons
kw = lambda x: tuple(x[i] ^ x[i + 1] for i in range(len(x) - 1))

t00, t01, t10, t11 = th[0, 0], th[0, 1], th[1, 0], th[1, 1]
# outside the Csiszar-Korner SW-optimal region (exact rationals)
assert (t00 - t10) * (t01 - t11) < 0 and (t00 - t01) * (t10 - t11) < 0
SW = Hx(list(th.values()))
KM = 2 * Hx([t00 + t11, t01 + t10])
R2 = ah_rate(2, refined, refined)
print("R2 (refined 2-letter) =", R2.str(15))
print("SW =", SW.str(12), "  KM =", KM.str(12))
assert SW - R2 > 0 and KM - R2 > 0
for m in range(2, 9):
    K = ah_rate(m, kw, kw)
    print(f"KW_{m} = {K.str(12)}   KW_{m} - R2 = {(K - R2).str(8)}")
    assert K - R2 > 0
print("CERTIFIED: R2 < min(SW, KM, KW_2, ..., KW_8) at P1")
