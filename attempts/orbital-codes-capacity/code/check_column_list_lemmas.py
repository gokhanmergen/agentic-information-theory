"""Finite checks for the combinatorial lemmas in
2026-12-08-claude-opus-5-5-list-and-rate-distortion.md.

(A) List-size bound: for psi: [m] -> [m] and t >= 0,
    #{pi in S_m : #{j : pi(j) != psi(j)} <= t} <= (m+1)^(2t).
(B) Repair lemma: the greedy completion pihat(psi) satisfies
    #{j : pihat(j) != pi(j)} <= 2 #{j : psi(j) != pi(j)} for every pi in S_m.
(C) Overflow bound used in the rate-distortion construction:
    sum_i (n_i - r_i)^+ <= sum_i |n_i - m p_i| + M0 with r_i = floor(m p_i)
    (exact rational arithmetic on random instances).
Exhaustive over all psi for m <= 5; seeded random psi for m = 6, 7.
"""
from itertools import permutations, product
from fractions import Fraction
from math import floor
from random import Random

rng = Random(20261208)


def repair(psi, m):
    pihat = [None] * m
    used = set()
    for j in range(m):
        if psi[j] not in used:
            pihat[j] = psi[j]
            used.add(psi[j])
    free = iter(sorted(set(range(m)) - used))
    for j in range(m):
        if pihat[j] is None:
            pihat[j] = next(free)
    assert sorted(pihat) == list(range(m))
    return pihat


checks_a = checks_b = 0
for m in range(1, 8):
    perms = list(permutations(range(m)))
    psis = product(range(m), repeat=m) if m <= 5 else (
        tuple(rng.randrange(m) for _ in range(m)) for _ in range(300))
    for psi in psis:
        dis = [sum(p[j] != psi[j] for j in range(m)) for p in perms]
        for t in range(m + 1):
            assert sum(d <= t for d in dis) <= (m + 1) ** (2 * t)
            checks_a += 1
        ph = repair(psi, m)
        for p, d in zip(perms, dis):
            assert sum(ph[j] != p[j] for j in range(m)) <= 2 * d
            checks_b += 1

checks_c = 0
for _ in range(2000):
    M0 = rng.randrange(1, 9)
    w = [rng.randrange(1, 20) for _ in range(M0)]
    tot = sum(w)
    p = [Fraction(x, tot) for x in w]
    m = rng.randrange(1, 60)
    n = [0] * M0
    for _ in range(m):
        n[rng.choices(range(M0), weights=w)[0]] += 1
    r = [floor(m * q) for q in p]
    lhs = sum(max(ni - ri, 0) for ni, ri in zip(n, r))
    rhs = sum(abs(ni - m * q) for ni, q in zip(n, p)) + M0
    assert lhs <= rhs
    checks_c += 1

print(f"(A) {checks_a} list-size checks, (B) {checks_b} repair checks, "
      f"(C) {checks_c} overflow checks: all passed")
