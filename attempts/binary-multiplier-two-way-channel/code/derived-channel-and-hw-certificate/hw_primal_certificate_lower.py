#!/usr/bin/env python3
"""Rigorous LOWER bound on the Hekstra-Willems parallel-channel bound C_HW for the BMC
(= catalog constant bmcHWParallelChannelBound): evaluate the four terms of the closed form
(problem file / Lean definition, with Lean's hwCrossover) at an explicit rational |U| = 3 point,
in mpmath.iv interval arithmetic.  The point is a rounding of the float optimiser
(attempt 2026-11-26, Details 5), symmetric: w = (w0, 1-2w0, w0), alpha = (a0, a1, b0),
beta = (b0, a1, a0).   Usage: python hw_primal_certificate_lower.py   (no arguments)"""
from fractions import Fraction as F
from mpmath import iv, mp
iv.prec = 120
w0, a0, b0, a1 = F(16435154, 10**8), F(96851812, 10**8), F(39816344, 10**8), F(71026383, 10**8)
w = [w0, 1 - 2*w0, w0]; al = [a0, a1, b0]; be = [b0, a1, a0]
assert all(0 <= x <= 1 for x in w + al + be) and sum(w) == 1
L2 = iv.log(2)
def I(q): return iv.mpf(q.numerator) / q.denominator
def lo(x): return mp.mpf(x._mpi_[0])
def hi(x): return mp.mpf(x._mpi_[1])
def h(q):  # binary entropy (bits) of an exact rational q in (0,1), as an interval
    assert 0 < q < 1
    x = I(q); return -(x*iv.log(x) + (1-x)*iv.log(1-x))/L2
r1 = r2 = iv.mpf(0)
for wu, a, b in zip(w, al, be):
    p = a*(1-b) / ((1-a)*b + a*(1-b))            # hwCrossover, exact rational, denominator > 0
    r1 += I(wu)*(I(b)*h(a) + I(1-b)*(h((1-a)*(1-p)) - I(1-a)*h(p)))
    r2 += I(wu)*(I(a)*h(b) + I(1-a)*(h((1-b)*p) - I(1-b)*h(p)))
P1 = sum(x*y for x, y in zip(w, al)); P2 = sum(x*y for x, y in zip(w, be))
P11 = sum(x*y*z for x, y, z in zip(w, al, be))
O1 = I(P2)*h(P11/P2); O2 = I(P1)*h(P11/P1)
T = {"r1 = I(X1;YB|X2U)": r1, "O1 = P2 h(P11/P2)": O1, "r2 = I(X2;YB|X1U)": r2, "O2 = P1 h(P11/P1)": O2}
for k, v in T.items():
    print(f"{k:20s} in [{mp.nstr(lo(v), 15)}, {mp.nstr(hi(v), 15)}]")
m = min(lo(v) for v in T.values())
print("CERTIFIED: C_HW >= min of the four terms >=", mp.nstr(m, 15))
assert m >= mp.mpf("0.64628315")
print("in particular C_HW >= 0.64628315")
