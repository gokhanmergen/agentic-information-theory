"""MILP lower bound for the integer frontier of the 4-variable Ingleton chamber.

Minimise  rho = 4m + sum_s rank_s d_s   over integers m >= 1, d_s >= 0,
subject to: the tight polymatroid h = m r + sum_s d_s v_s admits, for every selected copy
pattern (copy X_A over X_B), a Shannon polymatroid extension satisfying the copy-lemma
equalities.  Every almost-entropic h passes these constraints (copy lemma, closure).

Usage: python3 integer_frontier_milp.py [maxA] [m_fixed]
"""
import sys
from itertools import combinations
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from integer_frontier_core import R, V, RANKS, elemental


def subsets(lst):
    for k in range(len(lst) + 1):
        for c in combinations(lst, k):
            yield c


def patterns(maxA=2):
    out = []
    for a in range(1, maxA + 1):
        for A in combinations(range(4), a):
            rest = [x for x in range(4) if x not in A]
            for B in subsets(rest):
                if len(B) == 0:
                    continue
                out.append((A, B))
    return out


def build(pats, m_fixed=None):
    # variable layout: [m, d0..d9, then for each pattern its extension g (masks 1..2^n-1)]
    nvar = 11
    offs = []
    for A, B in pats:
        n = 4 + len(A)
        offs.append((nvar, n))
        nvar += (1 << n) - 1
    rows_A, lo, hi = [], [], []

    def row():
        return {}

    eqs, ineqs = [], []
    for (A, B), (off, n) in zip(pats, offs):
        idx = lambda S: off + S - 1  # S>0
        # extension restricted to original masks equals m r + sum d v
        for S in range(1, 16):
            d = {idx(S): 1.0, 0: -float(R[S])}
            for s in range(10):
                if V[s][S]:
                    d[1 + s] = d.get(1 + s, 0) - float(V[s][S])
            eqs.append(d)
        # Shannon
        for e in elemental(n):
            ineqs.append({idx(S): float(c) for S, c in e.items()})
        # copy: Y_A at positions 4.. ; map
        ymask = {a: 1 << (4 + t) for t, a in enumerate(A)}
        Bm = sum(1 << b for b in B)
        for T in subsets(list(A)):
            if not T:
                continue
            YT = sum(ymask[a] for a in T)
            XT = sum(1 << a for a in T)
            for U in subsets(list(B)):
                Um = sum(1 << u for u in U)
                eqs.append({idx(YT | Um): 1.0, idx(XT | Um): -1.0})
        YA = sum(ymask.values())
        # I(Y_A ; X_N | X_B) = 0
        d = {}
        for S, c in ((YA | Bm, 1), (15, 1), (YA | 15, -1), (Bm, -1)):
            d[idx(S)] = d.get(idx(S), 0) + c
        eqs.append(d)
    nrow = len(eqs) + len(ineqs)
    M = lil_matrix((nrow, nvar))
    lb = np.zeros(nrow)
    ub = np.zeros(nrow)
    for r_, d in enumerate(eqs):
        for k, v in d.items():
            M[r_, k] = v
    for t, d in enumerate(ineqs):
        r_ = len(eqs) + t
        for k, v in d.items():
            M[r_, k] = v
        ub[r_] = np.inf
    c = np.zeros(nvar)
    c[0] = 4
    for s in range(10):
        c[1 + s] = RANKS[s]
    integ = np.zeros(nvar)
    integ[:11] = 1
    lbv = np.zeros(nvar)
    ubv = np.full(nvar, np.inf)
    lbv[0] = 1
    if m_fixed is not None:
        lbv[0] = ubv[0] = m_fixed
    return c, LinearConstraint(M.tocsr(), lb, ub), integ, Bounds(lbv, ubv)


if __name__ == "__main__":
    maxA = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    mf = int(sys.argv[2]) if len(sys.argv) > 2 else None
    pats = patterns(maxA)
    c, cons, integ, bnds = build(pats, mf)
    res = milp(c, constraints=cons, integrality=integ, bounds=bnds,
               options={"time_limit": 300, "disp": False})
    print("patterns:", len(pats), "status:", res.status, res.message)
    if res.x is not None:
        x = np.round(res.x[:11]).astype(int)
        print("rho* >=", res.fun, " m =", x[0], " d =", list(x[1:]))
    # LP relaxation (ratio bound) for reference
    from scipy.optimize import milp as _m
    res2 = _m(c, constraints=cons, integrality=np.zeros_like(integ), bounds=bnds)
    print("LP relaxation:", res2.fun, "  => Ingleton-score lower bound", -1 / res2.fun if res2.fun else None)
