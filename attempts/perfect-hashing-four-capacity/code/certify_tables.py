#!/usr/bin/env python3
"""Exact certification of the numerical tables of paper/perfect-hashing-four-capacity
that are NOT covered by the Lean development (lean/InfoTheory/PaperProofs/PerfectHashingFourCapacity).

Only exact integer / rational arithmetic is used:
  * Table III: for each F2-additive code (generator pairs as printed in Table IV) the number S of
    separated 4-subsets is counted by brute force over all 4-subsets of codewords, the exact
    value pi = 24 S / M^4 is formed as a Fraction, and the printed rate lower bound r is certified
    by the integer inequality  2^p * (M^4 - 24 S)^q < (M^4)^q  for a rational p/q >= 3*l*r,
    i.e. (1/(3l)) log2(M^4/(M^4-24S)) > p/(3 l q) >= r.
  * Table II (b = 4..8): log2 k (k = 2..8) is enclosed in rational intervals [lo, hi] certified by
    2^p_lo <= k^q and k^q <= 2^p_hi; the three closed forms are then evaluated in exact rational
    interval arithmetic (all inputs positive, formulas monotone in each log), and the printed
    values are checked to be outward rounded (upper bounds rounded up, gains rounded down).
Run:  python3 certify_tables.py   (prints OK lines; raises AssertionError on any failure).
"""
from fractions import Fraction as F
from itertools import combinations


def par(x):
    return bin(x).count("1") & 1


def code(gens, m):
    return [tuple(par(u & h) + 2 * par(u & k) for (h, k) in gens) for u in range(2 ** m)]


def count_S(words):
    S = 0
    for a, b, c, d in combinations(words, 4):
        if any(len({a[i], b[i], c[i], d[i]}) == 4 for i in range(len(a))):
            S += 1
    return S


def cf_lower(x, tol):
    """A rational p/q <= x (Fraction x) with x - p/q < tol (continued-fraction convergents)."""
    best = None
    h0, h1, k0, k1 = 0, 1, 1, 0
    y = x
    while True:
        a = y.numerator // y.denominator
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        c = F(h1, k1)
        if c <= x and x - c < tol:
            return c
        if y == a:
            return best
        y = 1 / (y - a)


TABLE3 = {  # name: (m, generator pairs, printed S, printed rate lower bound)
    "A8_32": (5, [(5, 28), (16, 31), (23, 12), (10, 30), (6, 14), (7, 3), (29, 22), (9, 17)],
              24728, F(501734, 10 ** 7)),
    "A9_32": (5, [(27, 21), (31, 25), (18, 10), (3, 15), (8, 13), (19, 23), (16, 17), (7, 29),
                  (2, 28)], 26840, F(509081, 10 ** 7)),
    "A10_32": (5, [(10, 27), (24, 14), (21, 9), (30, 12), (13, 5), (20, 19), (29, 31), (11, 15),
                   (25, 3), (16, 17)], 28376, F(504137, 10 ** 7)),
    "A11_64": (6, [(7, 28), (6, 35), (53, 26), (1, 22), (56, 20), (21, 5), (63, 46), (41, 29),
                   (57, 51), (36, 12), (49, 50)], 477120, F(501602, 10 ** 7)),
}


def log2_float_free_upper_target(num, den, l, r):
    """Certify (1/(3l)) log2(num/den) > r exactly; return the certificate (p, q)."""
    # need p/q with 3*l*r < p/q < log2(num/den); search q upward with exact checks
    target = 3 * l * r
    for q in range(1, 200000):
        p = (target * q).numerator // (target * q).denominator + 1  # smallest p with p/q > target
        # check 2^p * den^q < num^q  <=>  p/q < log2(num/den)
        if 2 ** p * den ** q < num ** q:
            return p, q
    raise AssertionError("no certificate found")


def table3():
    for name, (m, gens, S_print, r_print) in TABLE3.items():
        words = code(gens, m)
        M = len(words)
        assert len(set(words)) == M, name
        S = count_S(words)
        assert S == S_print, (name, S, S_print)
        pi = F(24 * S, M ** 4)
        num, den = M ** 4, M ** 4 - 24 * S
        p, q = log2_float_free_upper_target(num, den, len(gens), r_print)
        print(f"OK {name}: M={M}, l={len(gens)}, S={S}, pi={pi}, "
              f"R4 > {float(r_print)} certified by 2^{p} * {den}^{q} < {num}^{q}")


def log2_interval(k, qmax=200000):
    """Rational lo <= log2 k <= hi from continued-fraction convergents of a high-precision value,
    each endpoint certified exactly: 2^p <= k^q (lower) and k^q <= 2^p (upper)."""
    from decimal import Decimal, getcontext
    getcontext().prec = 80
    if k & (k - 1) == 0:
        v = F(k.bit_length() - 1)
        return v, v
    x = Decimal(k).ln() / Decimal(2).ln()
    lo, hi = None, None
    h0, h1, k0, k1 = 0, 1, 1, 0
    y = x
    while k1 < qmax:
        a = int(y)
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        if k1 >= qmax:
            break
        if 2 ** h1 <= k ** k1:
            lo = F(h1, k1)
        if k ** k1 <= 2 ** h1:
            hi = F(h1, k1)
        y = 1 / (y - a)
    return lo, hi


def table2():
    L = {k: log2_interval(k) for k in range(2, 9)}

    def iv_mul(a, b):
        return (a[0] * b[0], a[1] * b[1])  # positive intervals

    def iv_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def iv_div(a, b):
        return (a[0] / b[1], a[1] / b[0])

    def c(x):
        return (F(x), F(x))

    printed = {  # b: (FK, pref, Thm1/Remark, gain)
        4: ("0.375000", "0.315790", "0.309838", "0.005951"),
        5: ("0.760783", "0.573029", "0.560794", "0.012234"),
        6: ("1.111112", "0.777090", "0.761354", "0.015735"),
        7: ("1.421589", "0.943712", "0.926316", "0.017395"),
        8: ("1.696382", "1.083632", "1.065613", "0.018018"),
    }
    for b in range(4, 9):
        lb1, lb2, lb = L[b - 1], L[b - 2], L[b]
        fk = iv_mul(c(F((b - 1) * (b - 2), b * b)), lb2)
        pref = iv_div(iv_mul(c((b - 1) * (b - 2)), iv_mul(lb, lb2)),
                      iv_add(iv_mul(c(b * b), lb), iv_mul(c((b - 1) * (b - 2)), lb2)))
        cc = iv_div(iv_mul(c((b - 1) ** 2 * (b - 2)), iv_mul(lb1, lb2)),
                    iv_mul(c(b), iv_add(iv_mul(c(b * (b - 1)), lb1), iv_mul(c((b - 2) ** 2), lb2))))
        gain_lo = pref[0] - cc[1]
        pf = printed[b]
        assert F(pf[0]) >= fk[1], (b, "FK")
        assert F(pf[1]) >= pref[1], (b, "pref")
        assert F(pf[2]) >= cc[1], (b, "cc")
        assert F(pf[3]) <= gain_lo, (b, "gain")
        print(f"OK Table II b={b}: FK<={pf[0]}, pref<={pf[1]}, Rcc<={pf[2]}, gain>={pf[3]}")


if __name__ == "__main__":
    table2()
    table3()
