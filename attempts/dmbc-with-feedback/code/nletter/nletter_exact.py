"""Exact (rational-probability, arb-ball entropy) evaluation of the n-letter
feedback functional of Claim 1:
    S(U,V,f) = I(U; Y1^n) + I(V; Y2^n),
U, V independent, X_i = f_i(U, V, Y1^{i-1}, Y2^{i-1}) deterministic.
Each such evaluation is one term of the left-c.e. enumeration in Claim 2; here it is
used for the dead-end checks (short blocks do not beat the no-feedback sum capacity).
Usage: python nletter_exact.py   (no arguments)
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from flint import arb, fmpq, ctx
ctx.prec = 200
LN2 = arb(2).log()
def A(x): return arb(fmpq(x.numerator, x.denominator))
def ent(dist):
    s = arb(0)
    for t in dist.values():
        if t: s -= A(t) * A(t).log()
    return s / LN2
def mi(joint):  # joint: dict (a,b)->prob
    pa, pb = defaultdict(F), defaultdict(F)
    for (a, b), t in joint.items(): pa[a] += t; pb[b] += t
    return ent(pa) + ent(pb) - ent(joint)

def evaluate(W, n, pu, pv, f):
    """W: dict x -> dict (y1,y2)->prob ; f(i,u,v,hist) -> x ; returns (I1, I2) arb."""
    J1, J2 = defaultdict(F), defaultdict(F)
    def rec(i, u, v, hist, pr):
        if i == n:
            J1[(u, tuple(h[0] for h in hist))] += pr
            J2[(v, tuple(h[1] for h in hist))] += pr
            return
        x = f(i, u, v, hist)
        for y, t in W[x].items():
            if t: rec(i + 1, u, v, hist + (y,), pr * t)
    for u, a in pu.items():
        for v, b in pv.items():
            rec(0, u, v, (), a * b)
    return mi(J1), mi(J2)

def bec(e):
    W = {}
    for x in (0, 1):
        d = defaultdict(F)
        for e1, e2 in product((0, 1), repeat=2):
            d[('e' if e1 else x, 'e' if e2 else x)] += (e if e1 else 1 - e) * (e if e2 else 1 - e)
        W[x] = dict(d)
    return W
def bsc(p):
    return {x: {(y1, y2): (p if y1 != x else 1 - p) * (p if y2 != x else 1 - p)
                for y1 in (0, 1) for y2 in (0, 1)} for x in (0, 1)}

def xor3(i, u, v, hist):
    if i == 0: return u
    if i == 1: return v
    (y11, y21), (y12, y22) = hist
    need1, need2 = y11 == 'e', y22 == 'e'
    if need1 and need2:
        if y21 != 'e' and y12 != 'e': return u ^ v
        return u
    if need1: return u
    if need2: return v
    return 0

if __name__ == "__main__":
    half = {0: F(1, 2), 1: F(1, 2)}
    e = F(1, 2)
    I1, I2 = evaluate(bec(e), 3, half, half, xor3)
    print("BEC(1/2) indep. erasures, 3-slot XOR feedback strategy:")
    print("  (I(U;Y1^3)+I(V;Y2^3))/3 =", ((I1 + I2) / 3).str(10), " vs no-feedback sum capacity 1/2")
    I1, I2 = evaluate(bec(e), 1, half, {0: F(1)}, lambda i, u, v, h: u)
    print("  n=1, U=X, V=const:", (I1 + I2).str(10))
    p = F(1, 10)
    I1, I2 = evaluate(bsc(p), 1, half, {0: F(1)}, lambda i, u, v, h: u)
    print("BSC(1/10) symmetric, n=1, U=X: ", (I1 + I2).str(10), "(= 1-h(1/10))")
