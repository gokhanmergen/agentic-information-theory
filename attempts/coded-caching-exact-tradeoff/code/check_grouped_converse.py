"""Exact small checks of the grouped caching converse. No optimizer is used."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def rank(words):
    pivots = {}
    for x in words:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def check_code(cache, groups, n):
    # One bit per file. The broadcast is a basis of the demanded file
    # vectors modulo the subspace already present at every receiver.
    K = len(cache)
    N = sum(map(len, groups))
    L = K-n
    t = comb(n+1, 2)
    g = len(groups[0])
    assert all(len(B) == g for B in groups)

    P = len(groups)
    b = P-L
    assert b > 0
    def z(i, S):
        return rank(cache[i] + [1<<j for j in S])-len(S)
    def missing(i, f):
        return 1 + z(i,[f])-z(i,[])
    total = sum(z(i,[]) for i in range(K))
    sigma = total - sum(1-missing(i,f) for i in range(K) for f in range(N))
    defect = total - sum(z(i,[])-z(i,B) for i in range(K) for B in groups)
    assert 0 <= defect <= sigma
    def span(rows):
        s = {0}
        for v in rows:
            s |= {w ^ v for w in s}
        return s
    common = set.intersection(*(span(rows) for rows in cache))
    R = 0
    for demand in combinations(range(N), K):
        mask = sum(1<<j for j in demand)
        R = max(R,K-rank(w for w in common if not w & ~mask))
    # Average over all background sets and all user prefixes.
    # Averaging the triangular weights over i-user subsets suffices.
    gap = 0
    for blocks in combinations(groups,b):
        B = sum(blocks, [])
        for i in range(1,n+1):
            for users in combinations(range(K), i):
                cost = [sum(missing(u,f) for u in users) for f in B]
                gap += (max(cost)-Q(sum(cost),len(B))) / comb(K,i)
    gap /= t * comb(P,b)
    lam = Q(K*b + comb(L,2), t)
    line = Q(2*K-n+1,n+1) - Q(K+1,n*(n+1)*N)*total
    assert R >= line + (sigma-lam*defect)/(K*N) + gap


if __name__ == '__main__':
    rng = Random(20261211)
    count = 0
    for K,P,n in [(4,3,2),(5,3,3),(6,4,3),(7,5,3)]:
        groups = [[2*j,2*j+1] for j in range(P)]
        for _ in range(12):
            cache = [[rng.randrange(1,4) << (2*j) for j in range(P)] for i in range(K)]
            check_code(cache,groups,n)
            check_code([v+[rng.randrange(1,4**P)] for v in cache],groups,n)
            count += 2
    print(count,'binary placement checks passed')
    for K in range(2,65):
        for n in range(1,K+1):
            L = K-n
            for m in (n-1,n):
                rate = Q(K-m,m+1)
                assert 1-Q(m,K)+(n*L-Q(m,K)*(n*L+comb(L+1,2)))/comb(n+1,2) == rate
    print('all adjacent MAN endpoint identities through K=64 passed')
