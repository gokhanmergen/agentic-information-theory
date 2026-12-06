"""Exact check of Claim 1 of 2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md:
for i.i.d. uniform binary x on Z and one Gallager replacement at position 0 (x_0 -> B1 B2, uniform), the number M_I
of positions k at which a single replacement of x_k yields the same output has law Pr(M_I = m) = m 2^{-(m+1)},
the same as for a single deletion (M_D = length of the run containing the deleted bit).
Method: brute force over x_{-W..W} and (B1, B2) (W = 9: 2^21 configurations), comparing output strings directly
for every candidate k in [-W+1, W-1] (window effects only affect events of probability <= 2^{-W+1})."""
import itertools
from collections import Counter
from fractions import Fraction
W = 9; L = 2*W + 1
cntI, cntD = Counter(), Counter()
for bits in itertools.product('01', repeat=L):
    x = ''.join(bits); c = W                   # position 0 is index W
    for B in ('00', '01', '10', '11'):
        y = x[:c] + B + x[c+1:]
        m = sum(1 for k in range(1, L-1) if x[:k] == y[:k] and x[k+1:] == y[k+2:])
        cntI[m] += 1
    yD = x[:c] + x[c+1:]
    cntD[sum(1 for k in range(1, L-1) if x[:k] + x[k+1:] == yD)] += 4
tot = 4*2**L
print(f" m   Pr(M_I=m)    Pr(M_D=m)    m 2^-(m+1)")
for m in range(1, 9):
    print(f"{m:2d}  {float(Fraction(cntI[m], tot)):.6f}    {float(Fraction(cntD[m], tot)):.6f}    {m/2**(m+1):.6f}")
import math
EI = sum(Fraction(v, tot)*0 for v in cntI.values())
print("E log2 M_I (window) =", sum(v/tot*math.log2(m) for m, v in cntI.items()),
      " E log2 M_D (window) =", sum(v/tot*math.log2(m) for m, v in cntD.items()), " c_D =", sum(m/2**(m+1)*math.log2(m) for m in range(1, 200)))
