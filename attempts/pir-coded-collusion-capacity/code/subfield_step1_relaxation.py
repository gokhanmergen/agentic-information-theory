#!/usr/bin/env python3
"""Step-1 (pair-marginal) relaxation for F_p-linear MDS-TPIR schemes on F_{p^m} storage, L = 1, M = 2, T = 2.

Necessary condition for a zero-error, 2-private scheme whose answers are F_p-linear in the stored data and
whose total download is D symbols of F_p (file size F = K m):  there exist probability distributions on
  V-tuples (V_1..V_N), V_n an F_p-subspace of server n's functionals, with lifted span = all F file functionals,
  U-tuples (U_1..U_N) with lifted span of dimension <= D - F,
having identical marginals on every server pair.  (V = file-1 parts, U = file-2 parts of the queried
subspaces after the WLOG symmetrisation "demand 2 = demand 1 with files swapped".)
If the LP is infeasible, a separating pair potential phi is found, rounded to rationals and checked exactly:
min over V-tuples of phi > max over U-tuples of phi.
Run:  nice -n 10 python3 subfield_step1_relaxation.py   (about 3 minutes; numpy + scipy/HiGHS)
"""
import itertools, sys, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

IRRED = {(2,2):[1,1,1], (2,3):[1,1,0,1], (3,2):[1,0,1], (3,3):[1,2,0,1], (2,4):[1,1,0,0,1]}  # low->high coeffs

class GF:
    def __init__(s, p, m):
        s.p, s.m = p, m; s.Q = p**m
        poly = IRRED[(p,m)]
        s.els = list(itertools.product(range(p), repeat=m))  # coefficient tuples low->high
        s.idx = {e:i for i,e in enumerate(s.els)}
        def mul(a, b):
            prod = [0]*(2*m-1)
            for i in range(m):
                for j in range(m): prod[i+j] = (prod[i+j] + a[i]*b[j]) % p
            for d in range(2*m-2, m-1, -1):
                c = prod[d]
                if c:
                    for i in range(m+1): prod[d-m+i] = (prod[d-m+i] - c*poly[i]) % p
            return tuple(prod[:m])
        s.M = [[s.idx[mul(a,b)] for b in s.els] for a in s.els]
        s.one = s.idx[tuple([1]+[0]*(m-1))]; s.zero = 0
        # primitive element candidates
    def vec(s, i): return s.els[i]

def rref_insert(basis, v, p):
    # basis: dict pivot->row (tuple), v: list; returns True if independent (inserted)
    v = list(v)
    for piv in sorted(basis):
        if v[piv]:
            c = v[piv]; row = basis[piv]
            v = [(a - c*b) % p for a, b in zip(v, row)]
    nz = [i for i,a in enumerate(v) if a]
    if not nz: return False
    piv = nz[0]; inv = pow(v[piv], p-2, p)
    v = [(a*inv) % p for a in v]
    for k in list(basis):
        r = basis[k]
        if r[piv]:
            c = r[piv]; basis[k] = tuple((a - c*b) % p for a,b in zip(r, v))
    basis[piv] = tuple(v)
    return True

def subspaces(p, m):
    vecs = [v for v in itertools.product(range(p), repeat=m)]
    seen = {}
    out = []
    for k in range(m+1):
        for comb in itertools.combinations(vecs[1:], k):
            B = {}
            ok = all(rref_insert(B, v, p) for v in comb)
            if not ok: continue
            key = tuple(sorted(B.items()))
            if key in seen: continue
            seen[key] = len(out); out.append([B[k2] for k2 in sorted(B)])
    return out

def run(p, m, N, K, D, gens_x, verbose=True):
    E = GF(p, m)
    F = K*m
    subs = subspaces(p, m)
    # generators: column for x: (1, x, ..., x^{K-1}); 'inf': (0,...,0,1)
    cols = []
    for x in gens_x:
        if x == 'inf': cols.append([E.zero]*(K-1) + [E.one])
        else:
            c = [E.one]
            for _ in range(K-1): c.append(E.M[c[-1]][x])
            cols.append(c)
    def lift(n, wvec):
        w = E.idx[tuple(wvec)]
        out = []
        for k in range(K): out += list(E.els[E.M[w][cols[n][k]]])
        return tuple(out)
    LB = [[[lift(n, b) for b in s] for s in subs] for n in range(N)]
    S = len(subs)
    def enum(cond_max):
        res = []
        def rec(n, cur, B):
            r = len(B)
            if cond_max is not None and r > cond_max: return
            if n == N:
                res.append(tuple(cur)); return
            for si in range(S):
                B2 = dict(B)
                for v in LB[n][si]: rref_insert(B2, v, p)
                rec(n+1, cur+[si], B2)
        rec(0, [], {})
        return res
    t0 = time.time()
    Ut = enum(D - F)
    allT = None
    # V tuples: full span F. enumerate all (S^N) with final check
    Vt = [t for t in enum(None) if len(spanbasis(t, LB, p)) == F] if S**N <= 3_000_000 else None
    if verbose: print(f"p={p} m={m} N={N} K={K} D={D} F={F}: subspaces {S}, V {len(Vt)}, U {len(Ut)}  ({time.time()-t0:.1f}s)")
    pairs = list(itertools.combinations(range(N), 2))
    rows = {}
    ri, ci, val = [], [], []
    for c, t in enumerate(Vt):
        for (i,j) in pairs:
            r = rows.setdefault((i,j,t[i],t[j]), len(rows)); ri.append(r); ci.append(c); val.append(1)
    nv = len(Vt)
    for c, t in enumerate(Ut):
        for (i,j) in pairs:
            r = rows.setdefault((i,j,t[i],t[j]), len(rows)); ri.append(r); ci.append(nv+c); val.append(-1)
    R = len(rows)
    for c in range(nv): ri.append(R); ci.append(c); val.append(1)
    for c in range(len(Ut)): ri.append(R+1); ci.append(nv+c); val.append(1)
    A = coo_matrix((val, (ri, ci)), shape=(R+2, nv+len(Ut))).tocsr()
    b = np.zeros(R+2); b[R] = b[R+1] = 1
    res = linprog(np.zeros(nv+len(Ut)), A_eq=A, b_eq=b, bounds=(0,None), method="highs")
    print("   step-1 LP:", "FEASIBLE" if res.status == 0 else "INFEASIBLE", f"(status {res.status})")
    return res, Vt, Ut, subs, LB

def spanbasis(t, LB, p):
    B = {}
    for n, si in enumerate(t):
        for v in LB[n][si]: rref_insert(B, v, p)
    return B


def certify(p, m, N, K, D, gx):
    res, Vt, Ut, subs, LB = run(p, m, N, K, D, gx)
    if res.status == 0:
        print("   feasible: no certificate"); return None
    pairs = list(itertools.combinations(range(N), 2))
    keys = {}
    for t in Vt + Ut:
        for (i,j) in pairs: keys.setdefault((i,j,t[i],t[j]), len(keys))
    nk = len(keys)
    # variables: y (nk, free in [-B,B]), a, c ; constraints: -phi(v) + a <= 0 ; phi(u) - c <= 0 ; a - c = 1
    ri, ci, val = [], [], []
    r = 0
    for t in Vt:
        for (i,j) in pairs: ri.append(r); ci.append(keys[(i,j,t[i],t[j])]); val.append(-1)
        ri.append(r); ci.append(nk); val.append(1); r += 1
    for t in Ut:
        for (i,j) in pairs: ri.append(r); ci.append(keys[(i,j,t[i],t[j])]); val.append(1)
        ri.append(r); ci.append(nk+1); val.append(-1); r += 1
    A = coo_matrix((val,(ri,ci)), shape=(r, nk+2)).tocsr()
    Aeq = np.zeros((1, nk+2)); Aeq[0, nk] = 1; Aeq[0, nk+1] = -1
    B = 50
    sol = linprog(np.zeros(nk+2), A_ub=A, b_ub=np.zeros(r), A_eq=Aeq, b_eq=[1],
                  bounds=[(-B,B)]*nk + [(None,None)]*2, method="highs-ipm")
    print("   dual LP:", sol.status)
    if sol.status != 0: return None
    for den in (1, 2, 3, 4, 6, 12, 24, 60, 120, 840):
        y = {k: Fraction(round(sol.x[v]*den), den) for k, v in keys.items()}
        phiV = min(sum(y[(i,j,t[i],t[j])] for (i,j) in pairs) for t in Vt)
        phiU = max(sum(y[(i,j,t[i],t[j])] for (i,j) in pairs) for t in Ut)
        if phiV > phiU:
            print(f"   EXACT certificate (denominator {den}): min_V phi = {phiV} > max_U phi = {phiU}; nonzero weights {sum(1 for v in y.values() if v)}")
            return y
    print("   rounding failed")
    return None

if __name__ == "__main__":
    # F4 element index: 0 -> 0, 1 -> x, 2 -> 1, 3 -> 1+x ; F9 (x^2+1): 0 -> 0, 1 -> i, 3 -> 1, 4 -> 1+i ;
    # F8 (x^3+x+1): 0 -> 0, 4 -> 1, 2 -> x, 1 -> x^2.  'inf' is the column (0,..,0,1).
    CASES = [  # (p, m, N, K, D, evaluation points)   comment
        (2, 2, 4, 2, 7, [0, 2, 1, 'inf']),        # sanity: (4,2,2,2), F4, rate 4/7: feasible
        (3, 2, 4, 2, 7, [0, 3, 1, 'inf']),        # sanity: (4,2,2,2), F9 over F3, rate 4/7: feasible
        (2, 2, 4, 2, 6, [0, 2, 1, 'inf']),        # sanity: rate 2/3 > 8/13 must be infeasible
        (2, 2, 5, 2, 6, [0, 2, 1, 3, 'inf']),     # (5,2,2,2), F4 over F2, rate 2/3
        (3, 2, 5, 2, 6, [0, 3, 1, 4, 'inf']),     # (5,2,2,2), F9 over F3, rate 2/3
        (2, 3, 5, 2, 9, [0, 4, 2, 1, 'inf']),     # (5,2,2,2), F8 over F2, rate 2/3
        (2, 2, 5, 3, 10, [0, 2, 1, 3, 'inf']),    # (5,3,2,2), F4 over F2, rate 3/5
        (3, 2, 5, 3, 10, [0, 3, 1, 4, 'inf']),    # (5,3,2,2), F9 over F3, rate 3/5
    ]
    for c in CASES:
        certify(*c)
