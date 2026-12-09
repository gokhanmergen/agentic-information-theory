"""Computable map of Theorem 2 in 2026-12-08-claude-opus-5-5-orthogonal-delay-primitive-embedding.md.

Input : a rational primitive relay channel P(y_D, y1 | x) (Fractions), integers L >= 1, m >= 1.
Output: integer weights (v1, v2) of the factorized relay-without-delay channel Gamma_{L,m}
        in the format of the frozen Lean statement (dmcOfWeights):
          X'  = X^L, Y1' = Y1^L, X1' = [m], Y' = Y_D^L x [m],
          W1'(y1'|x')            = prod_l P1(y1_l | x_l)                 (P1 = y1-marginal of P)
          W2'((yD',r)|x',a,y1')  = prod_l P(yD_l | x_l, y1_l) * 1{r = a} (noiseless m-ary link)
The script checks exactly (Fractions) that every row sums to one and that
sum_{y1'} W1' W2' restricted to the D-part equals P^{(x) L}, i.e. Gamma reproduces L independent
uses of P plus one noiseless m-ary relay symbol per super-letter (link rate log2(m)/L per use).
It does not compute any capacity.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm

def conditionals(P, X, YD, Y1):
    P1 = {(x, y1): sum(P[x][(yd, y1)] for yd in YD) for x in X for y1 in Y1}
    PD = {}
    for x in X:
        for y1 in Y1:
            for yd in YD:
                PD[(x, y1, yd)] = (P[x][(yd, y1)] / P1[(x, y1)] if P1[(x, y1)] > 0
                                   else F(1, len(YD)))          # arbitrary row where P1 = 0
    return P1, PD

def gamma(P, X, YD, Y1, L, m):
    P1, PD = conditionals(P, X, YD, Y1)
    Xs, Y1s, YDs = list(product(X, repeat=L)), list(product(Y1, repeat=L)), list(product(YD, repeat=L))
    W1 = {(xs, ys): eval_prod(P1[(xs[l], ys[l])] for l in range(L)) for xs in Xs for ys in Y1s}
    W2 = {}
    for xs, a, ys in product(Xs, range(m), Y1s):
        for yds, r in product(YDs, range(m)):
            W2[(xs, a, ys, yds, r)] = (eval_prod(PD[(xs[l], ys[l], yds[l])] for l in range(L))
                                       if r == a else F(0))
    return Xs, Y1s, YDs, W1, W2

def eval_prod(it):
    out = F(1)
    for v in it:
        out *= v
    return out

def to_weights(row):
    """Integer weights proportional to a rational row (the dmcOfWeights encoding)."""
    d = lcm(*(v.denominator for v in row))
    return [int(v * d) for v in row]

if __name__ == "__main__":
    p, L, m = F(1, 10), 2, 2                     # BSC primitive relay, link rate log2(2)/2 = 1/2
    X = YD = Y1 = (0, 1)
    P = {x: {(yd, y1): (1 - p if yd == x else p) * (1 - p if y1 == x else p)
             for yd in YD for y1 in Y1} for x in X}
    Xs, Y1s, YDs, W1, W2 = gamma(P, X, YD, Y1, L, m)
    for xs in Xs:
        assert sum(W1[(xs, ys)] for ys in Y1s) == 1
        for a, ys in product(range(m), Y1s):
            assert sum(W2[(xs, a, ys, yds, r)] for yds in YDs for r in range(m)) == 1
        for a in range(m):                       # induced (Y_D', Y1') law equals P^{(x)L}
            for yds, ys in product(YDs, Y1s):
                lhs = W1[(xs, ys)] * sum(W2[(xs, a, ys, yds, r)] for r in range(m))
                rhs = eval_prod(P[xs[l]][(yds[l], ys[l])] for l in range(L))
                assert lhs == rhs
    v1 = {xs: to_weights([W1[(xs, ys)] for ys in Y1s]) for xs in Xs}
    print("Gamma_{L=2,m=2} for BSC(1/10) primitive relay: |X'|=%d |Y1'|=%d |X1'|=%d |Y'|=%d"
          % (len(Xs), len(Y1s), m, len(YDs) * m))
    print("v1 row for x'=(0,0):", v1[(0, 0)])
    print("All exact checks passed.")
