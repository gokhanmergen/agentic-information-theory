#!/usr/bin/env python3
"""Enumerate binary cyclic codes of length n (up to multiplier equivalence) and
emit them in the input format of normbfs.c.

Polynomials over F_2 are Python ints (bit i = coefficient of x^i).

x^n - 1 = (x^m - 1)^(2^e), n = 2^e m, m odd.  x^m - 1 is split into its
irreducible factors by gcds with the cyclotomic-coset idempotents
theta_C(x) = sum_{j in C} x^j (these span the Boolean algebra of idempotents of
F_2[x]/(x^m - 1), so they separate its atoms).  A cyclic code is given by an
exponent vector (e_1..e_t), 0 <= e_i <= 2^e, generator g = prod M_i^{e_i}.
Multipliers x -> x^a (gcd(a, n) = 1) map M_i to the factor with roots
beta^{a^{-1} C}; codes are deduplicated under this action (permutation
equivalence, which preserves R and the multiset of norms; for cyclic codes all
coordinates are equivalent so a single coordinate suffices).

Usage: cyclic_codes.py NMIN NMAX RMIN RMAX [KMIN]
Line format: tag n r h_0..h_{n-1} 1 0   (norm requested at coordinate 0 only)
tag = n_k_g<hex generator>
"""
import sys
from math import gcd


def pdeg(a):
    return a.bit_length() - 1


def pmod(a, b):
    db = pdeg(b)
    while a and pdeg(a) >= db:
        a ^= b << (pdeg(a) - db)
    return a


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a


def pdiv(a, b):
    q = 0
    db = pdeg(b)
    while a and pdeg(a) >= db:
        s = pdeg(a) - db
        q ^= 1 << s
        a ^= b << s
    assert a == 0
    return q


def cosets(m):
    seen, out = set(), []
    for s in range(m):
        if s in seen:
            continue
        c, j = [], s
        while j not in c:
            c.append(j)
            j = (2 * j) % m
        seen.update(c)
        out.append(c)
    return out


def factor_xm1(m):
    """irreducible factors of x^m - 1 over F_2, m odd"""
    xm1 = (1 << m) | 1
    facs = [xm1]
    for C in cosets(m):
        th = sum(1 << j for j in C)
        new = []
        for f in facs:
            a = pgcd(f, th)
            b = pdiv(f, a) if a != 0 else f
            for p in (a, b):
                if pdeg(p) >= 1:
                    new.append(p)
        facs = new
    # sanity: product equals x^m - 1, number of factors = number of cosets
    prod = 1
    for f in facs:
        prod = pmul(prod, f)
    assert prod == xm1, m
    assert len(facs) == len(cosets(m)), m
    return sorted(facs)


def subs_xa(f, a, m):
    """f(x^a) reduced mod x^m - 1"""
    r = 0
    for i in range(pdeg(f) + 1):
        if f >> i & 1:
            r ^= 1 << ((i * a) % m)
    return r


def codes(n):
    e = 0
    m = n
    while m % 2 == 0:
        m //= 2
        e += 1
    E = 1 << e
    facs = factor_xm1(m)
    t = len(facs)
    xm1 = (1 << m) | 1
    # permutation of factors induced by each multiplier
    perms = []
    for a in range(1, n):
        if gcd(a, n) != 1:
            continue
        p = []
        for f in facs:
            img = pgcd(xm1, subs_xa(f, a, m) or xm1)
            p.append(facs.index(img))
        assert sorted(p) == list(range(t))
        perms.append(p)
    seen = set()
    out = []

    def rec(i, vec):
        if i == t:
            v = tuple(vec)
            canon = min(tuple(v[p.index(j)] for j in range(t)) for p in perms)
            if canon in seen:
                return
            seen.add(canon)
            out.append(v)
            return
        for x in range(E + 1):
            vec.append(x)
            rec(i + 1, vec)
            vec.pop()

    rec(0, [])
    res = []
    for v in out:
        g = 1
        for f, x in zip(facs, v):
            for _ in range(x):
                g = pmul(g, f)
        res.append(g)
    return res


def syndromes(n, g):
    r = pdeg(g)
    return [pmod(1 << j, g) for j in range(n)]


if __name__ == "__main__":
    nmin, nmax, rmin, rmax = map(int, sys.argv[1:5])
    kmin = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    for n in range(nmin, nmax + 1):
        for g in codes(n):
            r = pdeg(g)
            k = n - r
            if not (rmin <= r <= rmax) or k < kmin:
                continue
            h = syndromes(n, g)
            print(f"{n}_{k}_g{g:x} {n} {r} " + " ".join(map(str, h)) + " 1 0")
