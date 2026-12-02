"""Explicitly construct and verify a rank-16 circulant Haemers fitting matrix of G = C5^{v3}
over F_p (p = 2, 3, 7) and over Q: find f with fhat supported on 4 punctured lines (zero-sum),
build M_xy = f(y-x), check M_xx != 0, M_xy = 0 for y-x in D, and compute rank directly.
Run: python verify_circulant16.py"""
import itertools, sys
import numpy as np, flint
from haemers_circulant import LINES, D, PTS

def solve(p):
    for lines in itertools.combinations(LINES, 4):
        basis = [np.array([1 if sum(a*b for a, b in zip(xi, d)) % 5 == t else 0 for d in PTS])
                 for xi in lines for t in range(5)]
        Bm = np.array(basis).T  # 125 x 20 : f = Bm c
        Didx = [PTS.index(d) for d in D]
        cons = Bm[Didx].tolist() + [Bm.sum(0).tolist()]
        K = flint.nmod_mat(cons, p) if p else flint.fmpq_mat(len(cons), 20, [v for r in cons for v in r])
        # nullspace
        if p:
            X, nul = K.nullspace()
            vecs = [[int(X[i, j]) for i in range(20)] for j in range(nul)]
        else:
            # rational nullspace via rref
            R, rk = K.rref()
            piv = []
            r = 0
            for j in range(20):
                if r < rk and R[r, j] != 0:
                    piv.append(j); r += 1
            free = [j for j in range(20) if j not in piv]
            vecs = []
            for fj in free:
                v = [flint.fmpq(0)] * 20; v[fj] = flint.fmpq(1)
                for i, pj in enumerate(piv):
                    v[pj] = -R[i, fj]
                den = 1
                for x in v: den = den * x.q // np.gcd(den, x.q)
                vecs.append([int(x * den) for x in v])
        for v in vecs:
            f = Bm @ np.array(v, dtype=object)
            if (f[0] % p if p else f[0]) != 0:
                return lines, f
    return None

for p in (2, 3, 7, 0):
    lines, f = solve(p)
    idx = {v: i for i, v in enumerate(PTS)}
    M = [[f[idx[tuple((y[i]-x[i]) % 5 for i in range(3))]] for y in PTS] for x in PTS]
    Dset = set(D)
    mod = (lambda v: v % p) if p else (lambda v: v)
    ok = all(mod(M[i][i]) != 0 for i in range(125)) and all(
        mod(M[i][j]) == 0 for i, x in enumerate(PTS) for j, y in enumerate(PTS)
        if tuple((y[k]-x[k]) % 5 for k in range(3)) in Dset)
    rk = flint.nmod_mat([[int(v) for v in r] for r in M], p).rank() if p else flint.fmpz_mat([[int(v) for v in r] for r in M]).rank()
    print(f"{'Q' if p == 0 else 'F_%d' % p}: lines {lines}: fits={ok}, rank={rk}")
