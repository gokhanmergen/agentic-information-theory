"""Exact-rational distributions, ball-arithmetic (python-flint arb) entropies in bits."""
from flint import arb, fmpq
LN2 = arb(2).log()
def phi(p):
    p = fmpq(p)
    assert p >= 0
    if p == 0: return arb(0)
    a = arb(p); return -a*a.log()/LN2
def H(ps): return sum((phi(p) for p in ps), arb(0))
def hb(p): return phi(p) + phi(1 - fmpq(p))
def normalize_row(row):
    """rationals rounded from floats: force the row to sum to 1 by adjusting the largest entry"""
    row = [fmpq(x) for x in row]; k = max(range(len(row)), key=lambda i: row[i])
    row[k] = 1 - sum(row[i] for i in range(len(row)) if i != k)
    assert all(x >= 0 for x in row); return row
def blackwell_quantities(pw, S):
    """pw: p(w); S[k] = p(x|w=k) on x in {0,1,2}; Blackwell: Y1=1{x=2}, Y2=1{x!=0}.
    returns (I(W;Y1), I(W;Y2), H(Y1), H(Y2), H(Y1Y2|W))."""
    pi = [sum(pw[k]*S[k][x] for k in range(len(pw))) for x in range(3)]
    I1 = hb(pi[2]) - sum((arb(pw[k])*hb(S[k][2]) for k in range(len(pw))), arb(0))
    I2 = hb(pi[0]) - sum((arb(pw[k])*hb(S[k][0]) for k in range(len(pw))), arb(0))
    HYW = sum((arb(pw[k])*H(S[k]) for k in range(len(pw))), arb(0))
    return I1, I2, hb(pi[2]), hb(pi[0]), HYW
def amin(xs):
    m = xs[0]
    for x in xs[1:]: m = m.min(x)
    return m
