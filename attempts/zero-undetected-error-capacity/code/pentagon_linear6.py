#!/usr/bin/env python3
"""Random search over Z5-linear maximum independent sets of C5^6 (codes of size 125)
for the noisy pentagon, companion to 2026-12-11-claude-opus-5-5-pentagon-rigidity.md.

For each sampled 3x6 generator matrix over Z5 whose row space is an independent set of
the strong power C5^6 (every nonzero codeword has a coordinate equal to +-2), compute
the exact Forney/BLS value F_6(A, eps)/6 = (log|A| - E log N_A(Y))/6 with uniform input
on A, and compare it with the two-letter Shannon value (1/2)log5 - eps + eps^2/2.
It also re-checks the rigidity identity sum_{a in A cap N[y]} phi^{-d(a,y)} = 1.

Parameters: up to SAMPLES = 60000 random generator matrices, stopping after
MAXCODES = 1500 distinct independent codes; seed 20261211;
EPS = (0.01, 0.05, 0.1, 0.2, 0.3, 0.5).  Runtime: about 45 s.
Observed output: 1500 codes, 8 distinct T-profiles, best F_6/6 equals the two-letter
Shannon value at every EPS (difference 0 up to 2e-16); slopes {1, 1.195, 1.390, 1.441,
1.582, 1.636, 2, ...}.
"""
import itertools
import math

import numpy as np

SAMPLES = 60000
MAXCODES = 1500
SEED = 20261211
EPS = (0.01, 0.05, 0.1, 0.2, 0.3, 0.5)
n = 6
PHI = (1 + 5 ** 0.5) / 2

rng = np.random.default_rng(SEED)
coef = np.array(list(itertools.product(range(5), repeat=3)))          # 125 x 3
box = np.array(list(itertools.product((-1, 0, 1), repeat=n)))         # 729 x n
nshift = (box != 0).sum(axis=1)
pow5 = 5 ** np.arange(n)[::-1]


def index(v):
    return (v % 5) @ pow5


allY = np.array(list(itertools.product(range(5), repeat=n)))
IDX = np.stack([index(allY + s) for s in box]).astype(np.int32)   # 729 x 5^6
PW = PHI ** (-nshift.astype(float))


def analyse(A):
    # N(y) for every y: number of codewords in y + box
    occ = np.zeros(5 ** n, dtype=np.int64)
    occ[index(A)] = 1
    hits = occ[IDX]                      # 729 x 5^6
    N = hits.sum(axis=0)
    W = PW @ hits
    assert np.allclose(W, 1.0), "rigidity identity failed"
    assert (N[occ == 0] >= 2).all()
    logN = np.log2(N)
    # T_k = (1/|A|) sum_c sum_{|S|=k} 2^-k log N(c+S)
    T = np.zeros(n + 1)
    for s, k in zip(box, nshift):
        T[k] += (0.5 ** k) * logN[index(A + s)].sum()
    T /= len(A)
    return T


def F(T, eps):
    return (math.log2(125) - sum(eps ** k * (1 - eps) ** (n - k) * T[k] for k in range(n + 1))) / n


def shannon(eps):
    return 0.5 * math.log2(5) - eps + eps ** 2 / 2


seen = {}
for _ in range(SAMPLES):
    G = rng.integers(0, 5, size=(3, n))
    A = (coef @ G) % 5
    if len({tuple(r) for r in A}) != 125:
        continue
    nz = A[1:]
    if not ((nz == 2) | (nz == 3)).any(axis=1).all():
        continue
    key = tuple(sorted(map(tuple, A)))
    if len(seen) >= MAXCODES:
        break
    if key in seen:
        continue
    seen[key] = analyse(A)

print("distinct independent linear [6,3] codes found:", len(seen))
profiles = {}
for T in seen.values():
    k = tuple(np.round(T, 9))
    profiles[k] = profiles.get(k, 0) + 1
print("distinct T-profiles:", len(profiles))
for eps in EPS:
    vals = [F(np.array(k), eps) for k in profiles]
    print(f"eps={eps:5.2f}  best F_6/6 = {max(vals):.9f}   Shannon 2-letter = {shannon(eps):.9f}"
          f"   diff = {max(vals) - shannon(eps):+.3e}")
slopes = sorted({round(np.array(k)[1] / n, 9) for k in profiles})
print("first-order slopes T_1/n:", slopes[:10], "...")
