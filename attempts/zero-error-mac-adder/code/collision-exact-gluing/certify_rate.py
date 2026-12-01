#!/usr/bin/env python3
"""Standalone certificate for the collision-exact complement-gluing code
(attempts/zero-error-mac-adder/2026-11-30-claude-opus-5-5-collision-exact-gluing.md).

Seed (Balogh et al. 2023 / Yu 2026, eq. (44)): A0 (15 words), B0 (16 words) in {0,1}^6,
integer x <-> bits x_j = (x >> j) & 1.  Linear score S(v) = sum_j w_j v_j, w = WEIGHTS,
extended blockwise to length 6m.

Code of length n = 6m:
  A~ = A0^m  U  { 1 - x' : x' in A0^m,  Phi(x') > OMEGA },   Phi(x') = sum_r phi(x'_r)
  B~ = { y in B0^m : L <= S(y) <= L + OMEGA }
where phi(a') = min{ W - S(a) - S(a') : a in A0, a + a' - 1 in B0 - B0 } (W = sum w).

This script checks, with exact integer / rational arithmetic only:
  (1) (A0, B0) is uniquely decodable;
  (2) every 'bad' pair (a, a') (a + a' - 1 in B0 - B0) has W - S(a) - S(a') >= 0
      (the sign hypothesis of the gluing lemma), and tabulates phi;
  (3) |A~| and |B~| exactly (generating-function powers), and that the two parts of A~ are
      counted disjointly (Phi(x') > OMEGA >= 0 forces a non-complement-invariant block);
  (4) a rigorous rational enclosure of log2(|A~||B~|)/n, compared with Yu's published value;
  (5) [--brute m] an exhaustive unique-decodability check of the SAME construction for small m
      and every (omega, L), as an independent sanity check of the lemma.
Usage:  python3 certify_rate.py            (certificate, ~1 s)
        python3 certify_rate.py --brute 2  (adds exhaustive lemma check at m = 2)
"""
import argparse, itertools
from fractions import Fraction

A0 = (3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60)
B0 = (8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55)
D = 6
WEIGHTS = (0, 0, 1, 1, 1, 1)
M, OMEGA = 47, 15
YU_UPPER = Fraction("1.31863902920327531492028443956483")   # Yu (2026), upper end of his enclosure

def bits(x): return [(x >> j) & 1 for j in range(D)]
def tern(x): return sum(b * 3 ** j for j, b in enumerate(bits(x)))   # exact encoding of {0,1,2}^6 sums
def S(x, w=WEIGHTS): return sum(wj * b for wj, b in zip(w, bits(x)))

def check_seed():
    outs = {tern(a) + tern(b) for a in A0 for b in B0}
    assert len(outs) == len(A0) * len(B0), "seed not UD"

def phi_table(w=WEIGHTS):
    W = sum(w); full = (1 << D) - 1
    DB = {tern(b) - tern(c) for b in B0 for c in B0}
    phi = {}
    for ap in A0:
        terms = [W - S(a, w) - S(ap, w) for a in A0 if tern(a) + tern(ap) - tern(full) in DB]
        assert terms, "every seed word has its bad partner set non-empty here"
        assert min(terms) >= 0, "sign hypothesis violated"
        phi[ap] = min(terms)
    return phi

def poly_power(p, m):
    c = [1]
    for _ in range(m):
        new = [0] * (len(c) + len(p) - 1)
        for i, a in enumerate(c):
            if a:
                for j, b in enumerate(p):
                    if b: new[i + j] += a * b
        c = new
    return c

def counts(m, omega, w=WEIGHTS, L=None):
    phi = phi_table(w)
    pa = [0] * (max(phi.values()) + 1)
    for v in phi.values(): pa[v] += 1
    sb = [S(b, w) for b in B0]
    pb = [0] * (max(sb) + 1)
    for s in sb: pb[s] += 1
    a, b = poly_power(pa, m), poly_power(pb, m)
    assert sum(a) == len(A0) ** m and sum(b) == len(B0) ** m
    NA = len(A0) ** m + sum(a[omega + 1:])          # disjoint union, see docstring (3)
    if L is None:
        L = max(range(len(b) - omega), key=lambda s: (sum(b[s:s + omega + 1]), -s))
    NB = sum(b[L:L + omega + 1])
    return NA, NB, L

def ln_enclosure(x, terms=60):
    z = (x - 1) / (x + 1); zz = z * z; pw = z; s = Fraction(0)
    for j in range(terms):
        s += 2 * pw / (2 * j + 1); pw *= zz
    return s, s + 2 * pw / ((2 * terms + 1) * (1 - zz))

def log2_enclosure(N):
    e = N.bit_length() - 1
    lo, hi = ln_enclosure(Fraction(N, 1 << e)); l2lo, l2hi = ln_enclosure(Fraction(2))
    return e + lo / l2hi, e + hi / l2lo

def brute(m, w=WEIGHTS):
    """Exhaustive UD check of the construction at small m, all omega and window positions."""
    phi = phi_table(w); W = sum(w)
    T = lambda word: sum(tern(blk) * 729 ** r for r, blk in enumerate(word))
    wordsA = list(itertools.product(A0, repeat=m)); wordsB = list(itertools.product(B0, repeat=m))
    tested = 0
    for omega in range(0, W * m + 1):
        At = [T(x) for x in wordsA] + [T(tuple(63 - a for a in x)) for x in wordsA
                                        if sum(phi[a] for a in x) > omega]
        assert len(set(At)) == len(At)
        for L in range(0, W * m - omega + 1):
            Bt = [T(y) for y in wordsB if L <= sum(S(b, w) for b in y) <= L + omega]
            sums = {a + b for a in At for b in Bt}
            assert len(sums) == len(At) * len(Bt), ("collision", m, omega, L)
            tested += 1
    return tested

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--brute", type=int, default=0)
    args = ap.parse_args()
    check_seed()
    phi = phi_table()
    NA, NB, L = counts(M, OMEGA)
    n = D * M
    lo, hi = log2_enclosure(NA * NB)
    rlo, rhi = lo / n, hi / n
    print("seed UD: ok;  phi =", {a: phi[a] for a in A0})
    print(f"n = {n}, m = {M}, omega = {OMEGA}, window S(y) in [{L}, {L + OMEGA}]")
    print("|A~| =", NA); print("|B~| =", NB)
    dec = lambda q, k=30: f"{q.numerator * 10**k // q.denominator}"
    lo_s, hi_s = dec(rlo), dec(rhi)
    print(f"rate in [{lo_s[0]}.{lo_s[1:]}, {hi_s[0]}.{hi_s[1:]}]  (30 decimals, truncated)")
    assert rlo > YU_UPPER, "does not beat Yu's published value"
    print("rate lower end exceeds Yu (2026) upper end by %.3e" % float(rlo - YU_UPPER))
    if args.brute:
        for m in range(1, args.brute + 1):
            print(f"brute-force lemma check m={m}: {brute(m)} (omega, L) cases, no collision")

if __name__ == "__main__":
    main()
