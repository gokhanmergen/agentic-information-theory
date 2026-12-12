"""Exact Cascade points (Elyasi-Mohajer Thm 1) and the lines through consecutive modes.

Usage: python3 cascade_facets.py k d
"""
from fractions import Fraction as Fr
from math import comb, gcd
import sys


def casc(k, d, mu):
    t = d - k
    a = sum(t ** (mu - m) * comb(k, m) for m in range(mu + 1))
    b = sum(t ** (mu - m) * comb(k - 1, m - 1) for m in range(1, mu + 1))
    F = k * a - comb(k, mu + 1)
    return a, b, F


def facets(k, d):
    P = [casc(k, d, mu) for mu in range(1, k + 1)]
    out = []
    for mu in range(k - 1):
        a1, b1, F1 = P[mu]
        a2, b2, F2 = P[mu + 1]
        x1, y1, x2, y2 = Fr(a1, F1), Fr(b1, F1), Fr(a2, F2), Fr(b2, F2)
        wa, wb = y1 - y2, x2 - x1
        if wa < 0:
            wa, wb = -wa, -wb
        c = wa * x1 + wb * y1
        L = 1
        for v in (wa, wb, c):
            L = L * v.denominator // gcd(L, v.denominator)
        wa, wb, c = int(wa * L), int(wb * L), int(c * L)
        g = gcd(gcd(wa, wb), c)
        out.append((mu + 1, mu + 2, wa // g, wb // g, c // g))
    return P, out


if __name__ == "__main__":
    k, d = int(sys.argv[1]), int(sys.argv[2])
    P, F = facets(k, d)
    print("modes (alpha, beta, F):", P)
    for f in F:
        print("modes %d-%d: %d a + %d b >= %d" % f)
