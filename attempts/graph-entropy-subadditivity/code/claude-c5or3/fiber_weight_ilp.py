"""Fibre-weight relaxation for alpha(G (x) G), G = C5^{v3}  (claim: valid upper bound).

If S is independent in G (x) G, write S_x = {y : (x,y) in S}.  For every clique K of G the sets
S_x (x in K) are pairwise disjoint and their union is independent in G: two elements (x,y),(x',y')
with x, x' in K have x = x' or x ~_G x', so the y-half must carry the non-adjacency.  Hence
w(x) = |S_x| satisfies  sum_{x in K} w(x) <= alpha(G) = 8  for every clique K of G.
Any optimum (or proven dual bound) of   max sum w  s.t. w integer >= 0, w(K) <= 8 for K in a
SUBFAMILY of cliques   is an upper bound on alpha(G (x) G) (fewer constraints = relaxation).
Here the subfamily = all 391,600 maximum (10-)cliques of G, read from the output of cliques_G.cpp
(the 31,328 ten-cliques through 0) and translated.  Its LP relaxation is 100 (Rosenfeld-Hales).

Usage: python fiber_weight_ilp.py maxcliques10.txt [time_limit_s]
"""
import sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix

def code(v):
    return v[0] + 5 * v[1] + 25 * v[2]

def dec(c):
    return (c % 5, (c // 5) % 5, c // 25)

cl0 = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip()]
tl = float(sys.argv[2]) if len(sys.argv) > 2 else 1200
allc = set()
for c in cl0:
    pts = [dec(v) for v in c]
    for t in range(125):
        tt = dec(t)
        allc.add(tuple(sorted(code(tuple((p[i] + tt[i]) % 5 for i in range(3))) for p in pts)))
allc = sorted(allc)
print("ten-cliques of G:", len(allc))
rows = np.repeat(np.arange(len(allc)), 10)
cols = np.array(allc).ravel()
A = csr_matrix((np.ones(len(cols)), (rows, cols)), shape=(len(allc), 125))
t = time.time()
lp = milp(c=-np.ones(125), constraints=[LinearConstraint(A, -np.inf, 8)], bounds=Bounds(0, 8))
print("LP relaxation:", -lp.fun)
res = milp(c=-np.ones(125), constraints=[LinearConstraint(A, -np.inf, 8)],
           integrality=np.ones(125), bounds=Bounds(0, 8),
           options={"disp": True, "time_limit": tl, "mip_rel_gap": 0})
print("status:", res.status, res.message, f"({time.time()-t:.0f}s)")
print("best integer w found:", -res.fun if res.x is not None else None)
print("proven upper bound (mip dual bound):", -getattr(res, "mip_dual_bound", float("nan")))
if res.x is not None:
    w = np.round(res.x).astype(int)
    print("weight histogram:", np.bincount(w).tolist())
    print("w =", w.tolist())
