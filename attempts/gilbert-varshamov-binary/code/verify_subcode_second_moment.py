#!/usr/bin/env python3
"""Exact small-case check of the subcode second-moment barrier
(attempt 2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md).

For a uniform binary m x n matrix G, radius t, K = {y : wt(y) <= t}, and a subspace W of
F_2^m, let E_W be the event that x G is not in K for every nonzero x in W.  Z counts the
codimension-r subspaces W with E_W.  By exhaustive enumeration over all 2^(mn) matrices
this script checks, with exact rational arithmetic:

  (a) P(E_W1 & E_W2) >= P(E_W1) P(E_W2) / P(E_U),  U = W1 cap W2, for every pair;
  (b) P(E_U) <= (1 - a) / ((2^dim U - 1) a)          for every U with dim U >= 1;
  (c) E[Z^2] / E[Z]^2 >= (1 - 2^(2r-m)) (2^(m-2r) - 1) a / (1 - a)  when m >= 2r + 1.

No third-party packages.  Run: python3 verify_subcode_second_moment.py
"""
from fractions import Fraction
from itertools import product, combinations


def span(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return frozenset(s)


def subspaces(m, dim):
    out = set()
    for vs in combinations(range(1, 1 << m), dim):
        sp = span(vs)
        if len(sp) == 1 << dim:
            out.add(sp)
    return sorted(out, key=sorted)


def check(m, n, t, r):
    K = {y for y in range(1 << n) if bin(y).count("1") <= t}
    a = Fraction(len(K), 1 << n)
    total = 1 << (m * n)
    allsub = {d: subspaces(m, d) for d in range(0, m + 1)}
    W = allsub[m - r]
    # count, for each G, the low-weight message mask; accumulate event counts
    idx = {}
    for d in allsub:
        for s in allsub[d]:
            idx[s] = len(idx)
    masks = [sum(1 << x for x in s if x) for s in idx]
    single = [0] * len(idx)
    pair = {}
    Wi = [idx[w] for w in W]
    for rows in product(range(1 << n), repeat=m):
        img = [0] * (1 << m)
        for x in range(1, 1 << m):
            low = (x & -x).bit_length() - 1
            img[x] = img[x ^ (1 << low)] ^ rows[low]
        S = 0
        for x in range(1, 1 << m):
            if img[x] in K:
                S |= 1 << x
        good = [(S & mk) == 0 for mk in masks]
        for i, g in enumerate(good):
            if g:
                single[i] += 1
        for i in Wi:
            if good[i]:
                for j in Wi:
                    if good[j]:
                        pair[(i, j)] = pair.get((i, j), 0) + 1
    P = [Fraction(c, total) for c in single]
    ok = True
    # (a)
    for w1 in W:
        for w2 in W:
            u = w1 & w2
            p12 = Fraction(pair.get((idx[w1], idx[w2]), 0), total)
            if p12 * P[idx[u]] < P[idx[w1]] * P[idx[w2]]:
                ok = False
    # (b)
    for d in range(1, m + 1):
        for u in allsub[d]:
            if P[idx[u]] > (1 - a) / (((1 << d) - 1) * a):
                ok = False
    # (c)
    EZ = sum(P[i] for i in Wi)
    EZ2 = sum(Fraction(c, total) for c in pair.values())
    ratio = EZ2 / EZ ** 2
    bound = None
    if m >= 2 * r + 1:
        bound = (1 - Fraction(1, 2 ** (m - 2 * r))) * ((1 << (m - 2 * r)) - 1) * a / (1 - a)
        if ratio < bound:
            ok = False
    return ok, a, ratio, bound


if __name__ == "__main__":
    cases = [(3, 4, 1, 1), (3, 5, 1, 1), (3, 6, 1, 1), (4, 4, 1, 1), (3, 5, 2, 1),
             (4, 4, 0, 1), (5, 3, 0, 2)]
    allok = True
    for (m, n, t, r) in cases:
        ok, a, ratio, bound = check(m, n, t, r)
        allok &= ok
        print(f"m={m} n={n} t={t} r={r}: a={a} E[Z^2]/E[Z]^2={float(ratio):.6f} "
              f"bound(c)={None if bound is None else float(bound):} ok={ok}")
    print("ALL OK" if allok else "FAILURE")
