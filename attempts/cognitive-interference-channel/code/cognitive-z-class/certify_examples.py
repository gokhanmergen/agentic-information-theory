#!/usr/bin/env python3
"""Certified (exact-rational + interval-arithmetic) checks for Claims 7 and 8 of
attempts/cognitive-interference-channel/2026-12-01-claude-opus-5-5-cognitive-z-class.md

All channel entries and input pmfs are exact Fractions.  Structural facts are checked
with exact equality.  Mutual informations are enclosed with mpmath.iv (outward-rounded
interval arithmetic, 80-bit mantissa); a strict inequality is reported only if the
enclosures are disjoint.  Exact zeros are certified by exact rational identities
(product-form joint pmf), not by intervals.

Run: python3 certify_examples.py      (needs mpmath)

Lean indexing: transmitter 1 primary, transmitter 2 cognitive.

Example E (Claim 7): X1 = (A,B) in {0,1}^2 (index 2a+b), X2 in {0,1},
    Y1 = (A, B xor N), N ~ Bern(1/10)             (index 2a + y1')
    Y2 = X2 xor (A * Z), Z ~ Bern(1/4), Z independent of N.
Example L (Claim 8): X1, X2, Y1, Y2 in {0,1};  Y1 ~ Bern(1/2) independent of the inputs,
    Y2 = X1.
"""
from fractions import Fraction as F
from itertools import product
from mpmath import iv

iv.prec = 80

DELTA, QN = F(1, 10), F(1, 4)


def W_E(x1, x2, y1, y2):
    a, b = divmod(x1, 2)
    ya, yp = divmod(y1, 2)
    if ya != a:
        return F(0)
    w1 = (1 - DELTA) if yp == b else DELTA
    if a == 0:
        w2 = F(1) if y2 == x2 else F(0)
    else:
        w2 = (1 - QN) if y2 == x2 else QN
    return w1 * w2


def W_L(x1, x2, y1, y2):
    return F(1, 2) * (F(1) if y2 == x1 else F(0))


def joint(W, px, nx1, nx2, ny1, ny2):
    """exact joint over (x1,x2,y1,y2) for input pmf px[(x1,x2)]."""
    return {(a, b, c, d): px[(a, b)] * W(a, b, c, d)
            for a, b, c, d in product(range(nx1), range(nx2), range(ny1), range(ny2))}


def marg(J, idx):
    m = {}
    for k, v in J.items():
        kk = tuple(k[i] for i in idx)
        m[kk] = m.get(kk, F(0)) + v
    return m


def H_iv(m):
    s = iv.mpf(0)
    for v in m.values():
        if v > 0:
            pv = iv.mpf(v.numerator) / v.denominator
            s -= pv * iv.log(pv) / iv.log(2)
    return s


def cmi_iv(J, A, B, C):
    return H_iv(marg(J, A + C)) + H_iv(marg(J, B + C)) - H_iv(marg(J, A + B + C)) - H_iv(marg(J, C))


def cond_indep_exact(J, A, B, C):
    """exact check that A and B are conditionally independent given C under J."""
    mABC, mAC, mBC, mC = marg(J, A + B + C), marg(J, A + C), marg(J, B + C), marg(J, C)
    na, nb = len(A), len(B)
    for k, v in mABC.items():
        a, b, c = k[:na], k[na:na + nb], k[na + nb:]
        if v * mC[c] != mAC[a + c] * mBC[b + c]:
            return False
    # also zero-probability cells of the product must be zero in the joint: covered by the
    # fact that marg(J, A+B+C) contains every key of the full product range in J.
    return True


def fmt(x):
    return f"[{float(x.a):.12f}, {float(x.b):.12f}]"


def main():
    ok = True
    X1, X2, Y1, Y2 = 0, 1, 2, 3
    print("== Example E (Claim 7) ==")
    # (a) stochastic matrix
    rows = all(sum(W_E(x1, x2, y1, y2) for y1 in range(4) for y2 in range(2)) == 1
               for x1 in range(4) for x2 in range(2))
    print("W_E rows sum to 1 (exact):", rows); ok &= rows
    # (b) Z structure: Y1-marginal independent of x2
    z = all(sum(W_E(x1, 0, y1, y2) for y2 in range(2)) == sum(W_E(x1, 1, y1, y2) for y2 in range(2))
            for x1 in range(4) for y1 in range(4))
    print("Y1-marginal free of x2 (exact):", z); ok &= z
    # (c) Y2-marginal depends on x1 only through a = x1 // 2
    def w2(x1, x2, y2):
        return sum(W_E(x1, x2, y1, y2) for y1 in range(4))
    dep = all(w2(x1, x2, y2) == w2(2 * (x1 // 2), x2, y2)
              for x1 in range(4) for x2 in range(2) for y2 in range(2))
    print("Y2-marginal depends on x1 only via a(x1) (exact):", dep); ok &= dep
    # (d) a(X1) recoverable from Y1: W1(y1|x1) > 0 implies y1 // 2 == x1 // 2
    rec = all(W_E(x1, x2, y1, y2) == 0 or y1 // 2 == x1 // 2
              for x1, x2, y1, y2 in product(range(4), range(2), range(4), range(2)))
    print("a(X1) = Y1 // 2 almost surely (exact):", rec); ok &= rec
    # (e) not semi-deterministic: some W2(y2|x1,x2) not in {0,1}
    nsd = any(w2(x1, x2, y2) not in (0, 1) for x1 in range(4) for x2 in range(2) for y2 in range(2))
    print("Y2 is not a deterministic function of (X1,X2) (exact):", nsd); ok &= nsd
    w1 = lambda x1, y1: sum(W_E(x1, 0, y1, y2) for y2 in range(2))
    nd1 = any(w1(x1, y1) not in (0, 1) for x1 in range(4) for y1 in range(4))
    print("Y1 is not a deterministic function of X1 (exact):", nd1); ok &= nd1
    # (f) BCD fails at U const, X1 uniform, X2 uniform independent
    px = {(a, b): F(1, 8) for a in range(4) for b in range(2)}
    J = joint(W_E, px, 4, 2, 4, 2)
    i_x1y2_zero = cond_indep_exact(J, [X1], [Y2], [])
    i_x1y1 = cmi_iv(J, [X1], [Y1], [])
    i_x1y2 = cmi_iv(J, [X1], [Y2], [])
    print("I(X1;Y2) = 0 exactly (X1 independent of Y2, exact):", i_x1y2_zero, " enclosure", fmt(i_x1y2))
    print("I(X1;Y1) in", fmt(i_x1y1), " (= 2 - h(1/10) = 1.531004406410...)")
    bcd_fail = i_x1y2_zero and i_x1y1.a > 0
    print("=> I(U,X1;Y1) > I(U,X1;Y2) for U const: BCD condition violated (certified):", bcd_fail)
    ok &= bcd_fail
    # (g) MYK strong interference first condition I(X2;Y2|X1) <= I(X2;Y1|X1) fails
    i_x2y1 = cond_indep_exact(J, [X2], [Y1], [X1])
    i_x2y2 = cmi_iv(J, [X2], [Y2], [X1])
    print("I(X2;Y1|X1) = 0 exactly:", i_x2y1, "; I(X2;Y2|X1) in", fmt(i_x2y2),
          " (= 1 - h(1/4)/2 = 0.594361...)")
    myk_fail = i_x2y1 and i_x2y2.a > 0
    print("=> strong-interference condition violated (certified):", myk_fail); ok &= myk_fail

    print("\n== Example L (Claim 8) ==")
    rows = all(sum(W_L(x1, x2, y1, y2) for y1 in range(2) for y2 in range(2)) == 1
               for x1 in range(2) for x2 in range(2))
    print("W_L rows sum to 1 (exact):", rows); ok &= rows
    # p: V const, U = X1, X1 uniform, X2 = 0
    pxL = {(0, 0): F(1, 2), (1, 0): F(1, 2), (0, 1): F(0), (1, 1): F(0)}
    JL = joint(W_L, pxL, 2, 2, 2, 2)
    a_y = cmi_iv(JL, [X1], [Y2], []) - cmi_iv(JL, [X1], [Y1], [])   # U = X1, V const
    t = cmi_iv(JL, [X1], [Y1], [])
    y1_indep = cond_indep_exact(JL, [X1], [Y1], [])
    print("U = X1, V const: A_Y = I(X1;Y2) - I(X1;Y1) in", fmt(a_y), "; T = I(X1;Y1) = 0 exactly:", y1_indep)
    s = t + a_y
    lmgs_pt = a_y.a > 0.999999 and y1_indep and s.a > 0.999999
    print("=> (R1,R2) = (0,1) lies in P_out(p) and in the LMGS Thm-1 rectangle (certified):", lmgs_pt)
    ok &= lmgs_pt
    # WVA term I(X2;Y2|X1) = 0 for every input pmf: Y2 = X1 exactly
    wva0 = all(W_L(x1, 0, y1, y2) == W_L(x1, 1, y1, y2)
               for x1, y1, y2 in product(range(2), range(2), range(2)))
    print("W_L does not depend on x2 at all (exact) => I(X2;Y2|X1) = 0 for every p:", wva0)
    ok &= wva0
    print("\nALL CERTIFIED" if ok else "\nFAILURE")


if __name__ == '__main__':
    main()
