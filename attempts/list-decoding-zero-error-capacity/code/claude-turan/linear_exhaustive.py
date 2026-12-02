"""Exhaustive version of linear_scan.py: enumerate EVERY k-dim subspace of F_3^m via reduced
row-echelon generator matrices and compute p_ns(Unif K) exactly (integer counts).

  p_ns(Unif K) = |K|^-2 #{(a,b) in K^2 : for all i, a_i = 0 or b_i = 0 or a_i = b_i}

usage: python linear_exhaustive.py m        prints, per k, #subspaces and the exact optimum.
"""
import sys, itertools
from fractions import Fraction
import numpy as np


def rref_mats(k, m):
    for piv in itertools.combinations(range(m), k):
        free = [(r, c) for r in range(k) for c in range(m) if c > piv[r] and c not in piv]
        for vals in itertools.product(range(3), repeat=len(free)):
            G = np.zeros((k, m), dtype=np.int64)
            for r in range(k):
                G[r, piv[r]] = 1
            for (r, c), v in zip(free, vals):
                G[r, c] = v
            yield G


def main():
    m = int(sys.argv[1])
    for k in range(1, m + 1):
        coeffs = np.array(list(itertools.product(range(3), repeat=k)))
        best, bestG, cnt = None, None, 0
        for G in rref_mats(k, m):
            cnt += 1
            K = (coeffs @ G) % 3
            A = K[:, None, :]; B = K[None, :, :]
            c = int(((A == 0) | (B == 0) | (A == B)).all(-1).sum())
            p = Fraction(c, len(K) ** 2)
            if best is None or p < best:
                best, bestG = p, G
        print(f"m={m} k={k} subspaces={cnt} min p_ns={best} E={-np.log2(float(best))/m:.6f} G={bestG.tolist()}", flush=True)


if __name__ == "__main__":
    main()
