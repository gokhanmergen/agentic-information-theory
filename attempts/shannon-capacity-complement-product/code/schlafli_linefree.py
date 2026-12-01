"""Schlafli puncturing obstruction: (i) weight distributions of the row spaces of I - A(Sbar) over
F_2,F_3,F_5,F_7 (min weight 11); (ii) max line-free subset of GQ(2,4) (MILP) and theta(S[W]) for
random maximal line-free W (sampled, NOT exhaustive)."""
import itertools
from collections import Counter
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from cplib import complement, rank_mod_p, schlafli_intersection, theta

A, V = schlafli_intersection(); n = 27; Sch = complement(A); M = np.eye(n, dtype=np.int64) - A
for p in (2, 3, 5, 7):
    B = []
    for row in M % p:
        if rank_mod_p(np.array(B + [row]), p) > len(B):
            B.append(row)
    C = (np.array(list(itertools.product(range(p), repeat=len(B))), dtype=np.int64)[1:] @ np.array(B)) % p
    print(p, len(B), "min weight", int((C != 0).sum(1).min()))
lines = [t for t in itertools.combinations(range(n), 3) if A[t[0], t[1]] and A[t[0], t[2]] and A[t[1], t[2]]]
L = np.zeros((len(lines), n))
for i, t in enumerate(lines):
    L[i, list(t)] = 1
res = milp(-np.ones(n), constraints=LinearConstraint(L, 0, 2), integrality=np.ones(n), bounds=Bounds(0, 1))
print("lines", len(lines), "max line-free size", round(-res.fun))
rng = np.random.default_rng(0); seen = {}
for _ in range(3000):
    W = []
    for v in rng.permutation(n):
        if all(L[i, W + [v]].sum() <= 2 for i in range(len(lines))):
            W.append(v)
    key = tuple(sorted(W))
    if key not in seen:
        Wl = list(key)
        th = theta(Sch[np.ix_(Wl, Wl)]); r = np.linalg.matrix_rank(M[np.ix_(Wl, Wl)].astype(float))
        seen[key] = (len(Wl), round(th, 4), r, round(r * th, 3))
print(len(seen), "distinct maximal line-free sets; best (m, theta, rank, product):",
      sorted(seen.values(), key=lambda x: x[3] - x[0])[:3])
