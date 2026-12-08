#!/usr/bin/env python3
"""Exact checks of the pivotal-survivor bound (attempt 2026-12-08-claude-opus-5-5-pivotal-survivors).

For random binary views G (r x m) and a target column e in the span:
  (a) pointwise: for every survivor set S with e in span(G_S): 2d <= |S| + m0(S),
      where d = min recovery size and m0(S) = #{j in S : e not in span(G_{S \\ j})};
  (b) Russo: E[m0(S) 1_A] = theta * P'(theta)  (exact polynomial identity, checked at rationals);
  (c) the bound P(theta0) <= Pr[Bin(m,theta1) > 2d-K] + (theta0/theta1)^K on a grid.
Exact rational arithmetic throughout.  Usage: python3 verify_pivotal_survivors.py [seed] [trials] [rmin rmax mmin mmax]
"""
import itertools, random, sys
from fractions import Fraction as Fr
from math import comb

def rank(vecs):
    basis = []  # ints as bit vectors, reduced
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)

def in_span(vecs, e):
    return rank(list(vecs) + [e]) == rank(vecs)

def check(r, m, rng):
    G = [rng.randrange(1, 1 << r) for _ in range(m)]
    e = rng.randrange(1, 1 << r)
    if not in_span(G, e):
        return None
    d = min(len(S) for k in range(1, m + 1) for S in itertools.combinations(range(m), k)
            if in_span([G[j] for j in S], e))
    # coefficients: A_k = #successful S with |S| = k, M_k = sum over successful S of m0(S)
    A = [0] * (m + 1); M = [0] * (m + 1)
    for mask in range(1 << m):
        S = [j for j in range(m) if mask >> j & 1]
        if not in_span([G[j] for j in S], e):
            continue
        m0 = sum(1 for j in S if not in_span([G[i] for i in S if i != j], e))
        assert 2 * d <= len(S) + m0, (G, e, S, d, m0)
        A[len(S)] += 1; M[len(S)] += m0
    P = lambda t: sum(A[k] * t**k * (1 - t)**(m - k) for k in range(m + 1))
    dP = lambda t: sum(A[k] * (k * t**(k - 1) * (1 - t)**(m - k) - (m - k) * t**k * (1 - t)**(m - k - 1))
                       for k in range(m + 1))
    grid = [Fr(i, 10) for i in range(1, 10)]
    for t in grid:
        Em0 = sum(M[k] * t**k * (1 - t)**(m - k) for k in range(m + 1))
        assert Em0 == t * dP(t), "Russo identity failed"
    for t0 in grid:
        for t1 in grid + [Fr(1)]:
            if t1 < t0:
                continue
            for K in range(1, 2 * d + 1):
                tail = sum(comb(m, s) * t1**s * (1 - t1)**(m - s) for s in range(m + 1) if s > 2 * d - K)
                assert P(t0) <= tail + (t0 / t1)**K, (G, e, t0, t1, K)
    return d

if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    rmin, rmax, mmin, mmax = (map(int, sys.argv[3:7]) if len(sys.argv) > 6 else (2, 5, 2, 10))
    rng = random.Random(seed)
    done = 0; ds = {}
    while done < trials:
        r = rng.randint(rmin, rmax); m = rng.randint(mmin, mmax)
        d = check(r, m, rng)
        if d is None:
            continue
        done += 1; ds[d] = ds.get(d, 0) + 1
    print(f"OK: {trials} spanning views checked (seed {seed}); min-recovery histogram {sorted(ds.items())}")
