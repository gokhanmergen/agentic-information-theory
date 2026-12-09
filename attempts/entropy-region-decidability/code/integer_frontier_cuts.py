"""Cutting-plane MILP lower bound for the integer Ingleton frontier, with iterated copy steps.

A copy scheme is a list of steps (A, B) of variable-index tuples; step t copies X_A over X_B
inside the current variable set (new variables appended), i.e. (Y_A, X_B) ~ (X_A, X_B) and
I(Y_A ; all current | X_B) = 0.  Every entropic h has, for every scheme, a Shannon polymatroid
extension satisfying these equalities (copy lemma, applied step by step); by closure the same
holds for almost-entropic h.  So a point with no extension is NOT almost entropic.

Loop: MILP over integer (m, d) with the current schemes -> candidate -> random search for a
scheme whose LP is infeasible at the candidate -> add scheme -> repeat.
Usage: python3 integer_frontier_cuts.py ROUNDS TRIALS SEED [m_fixed]
"""
import sys
import random
import time
from itertools import combinations
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
from integer_frontier_core import R, V, RANKS, elemental, point

_ELEM = {}


def elem(n):
    if n not in _ELEM:
        _ELEM[n] = elemental(n)
    return _ELEM[n]


def subsets(lst):
    for k in range(len(lst) + 1):
        for c in combinations(lst, k):
            yield c


def scheme_rows(scheme):
    """Return (n, eq_rows, ineq_rows) over masks 1..2^n-1 of the final variable set;
    rows are dicts mask->coef; eq rows are '=0', ineq rows '>=0'."""
    n = 4
    eqs = []
    for A, B in scheme:
        ymask = {a: 1 << (n + t) for t, a in enumerate(A)}
        Bm = sum(1 << b for b in B)
        allm = (1 << n) - 1
        for T in subsets(list(A)):
            if not T:
                continue
            YT = sum(ymask[a] for a in T)
            XT = sum(1 << a for a in T)
            for U in subsets(list(B)):
                Um = sum(1 << u for u in U)
                eqs.append({YT | Um: 1.0, XT | Um: -1.0})
        YA = sum(ymask.values())
        d = {}
        for S, c in ((YA | Bm, 1), (allm, 1), (YA | allm, -1), (Bm, -1)):
            if S:
                d[S] = d.get(S, 0) + c
        eqs.append(d)
        n += len(A)
    return n, eqs, elem(n)


def lp_feasible(h, scheme):
    n, eqs, ineqs = scheme_rows(scheme)
    nv = (1 << n) - 1
    Aeq, beq = [], []
    for S in range(1, 16):
        row = np.zeros(nv)
        row[S - 1] = 1
        Aeq.append(row)
        beq.append(h[S])
    for d in eqs:
        row = np.zeros(nv)
        for S, c in d.items():
            row[S - 1] += c
        Aeq.append(row)
        beq.append(0)
    Aub = np.zeros((len(ineqs), nv))
    for t, d in enumerate(ineqs):
        for S, c in d.items():
            Aub[t, S - 1] -= c
    res = linprog(np.zeros(nv), A_ub=Aub, b_ub=np.zeros(len(ineqs)), A_eq=np.array(Aeq),
                  b_eq=np.array(beq), bounds=(None, None), method="highs")
    return res.status == 0


def milp_bound(schemes, m_fixed=None, time_limit=120):
    nvar = 11
    blocks = []
    for sc in schemes:
        n, eqs, ineqs = scheme_rows(sc)
        blocks.append((nvar, n, eqs, ineqs))
        nvar += (1 << n) - 1
    rows, lbs, ubs = [], [], []
    for off, n, eqs, ineqs in blocks:
        for S in range(1, 16):
            d = {off + S - 1: 1.0, 0: -float(R[S])}
            for s in range(10):
                if V[s][S]:
                    d[1 + s] = -float(V[s][S])
            rows.append(d); lbs.append(0); ubs.append(0)
        for e in eqs:
            rows.append({off + S - 1: c for S, c in e.items()}); lbs.append(0); ubs.append(0)
        for e in ineqs:
            rows.append({off + S - 1: float(c) for S, c in e.items()}); lbs.append(0); ubs.append(np.inf)
    M = lil_matrix((len(rows), nvar))
    for i, d in enumerate(rows):
        for k, v in d.items():
            M[i, k] = v
    c = np.zeros(nvar)
    c[0] = 4
    c[1:11] = RANKS
    integ = np.zeros(nvar)
    integ[:11] = 1
    lb = np.full(nvar, -np.inf)
    ub = np.full(nvar, np.inf)
    lb[:11] = 0
    lb[0] = 1
    if m_fixed:
        lb[0] = ub[0] = m_fixed
    res = milp(c, constraints=LinearConstraint(csr_matrix(M), lbs, ubs), integrality=integ,
               bounds=Bounds(lb, ub), options={"time_limit": time_limit})
    x = np.round(res.x[:11]).astype(int)
    return res.fun, int(x[0]), [int(t) for t in x[1:]]


def random_scheme(rng, steps):
    sc = []
    n = 4
    for _ in range(steps):
        a = rng.choice([1, 1, 2])
        A = tuple(sorted(rng.sample(range(n), a)))
        rest = [x for x in range(n) if x not in A]
        B = tuple(sorted(rng.sample(rest, rng.randint(1, min(len(rest), 3)))))
        sc.append((A, B))
        n += a
        if n > 7:
            break
    return sc


if __name__ == "__main__":
    rounds, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    mf = int(sys.argv[4]) if len(sys.argv) > 4 else None
    rng = random.Random(seed)
    # start: all single steps copying one variable over a pair (ZY-type)
    schemes = [[((a,), B)] for a in range(4) for B in combinations([x for x in range(4) if x != a], 2)]
    t0 = time.time()
    for rd in range(rounds):
        val, m, d = milp_bound(schemes, mf)
        h = point(m, d)
        print(f"round {rd}: schemes={len(schemes)} rho>= {val:.3f} cand m={m} d={d}  ({time.time()-t0:.0f}s)", flush=True)
        found = None
        for t in range(trials):
            sc = random_scheme(rng, rng.choice([1, 2, 2, 3]))
            if not lp_feasible(h, sc):
                found = sc
                break
        if found is None:
            print("no cut found; candidate survives", trials, "random schemes")
            break
        print("   cut:", found, flush=True)
        schemes.append(found)
