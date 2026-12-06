"""Exact verification that the S_5 x S_1-fixed slice of cl(L_6) equals the Shannon slice.
1. P = Shannon inequalities restricted to the slice (exact integers).
2. R = extreme rays found by cdd; each is checked exactly to satisfy P and to have a tight set of rank d-1.
3. Facets of cone(R) (cdd on the V-side, then exact nullspace + exact sign check on all of R) must each
   be a positive multiple of a row of P  =>  cone(R) contains P; with R in P this gives cone(R) = P.
4. For each ray, a witness arrangement over GF(p) is re-evaluated by exact rank computation and its
   slice average is checked to be a positive multiple of the ray => R lies in the slice of L_6.
"""
import pickle, sys
import numpy as np, sympy, cdd
from fractions import Fraction
from symslice import *

D = pickle.load(open(sys.argv[1], "rb"))
sl = Slice(D["sizes"])
P = [tuple(int(x) for x in c) for c in D["P"]]
R = D["rays"]
dot = lambda a, b: sum(Fraction(x) * y for x, y in zip(a, b))
for r in R:
    assert all(dot(c, r) >= 0 for c in P)
    tight = [c for c in P if dot(c, r) == 0]
    assert sympy.Matrix(tight).rank() == sl.d - 1
# facets of cone(R)
mat = cdd.matrix_from_array([[0.0] + [float(x) for x in r] for r in R], rep_type=cdd.RepType.GENERATOR)
H = cdd.copy_inequalities(cdd.polyhedron_from_matrix(mat)).array
from run_slice import slice_ineqs
Pset = {normalise(c) for c in slice_ineqs(sl, shannon_ineqs(N))}  # Shannon rows only
nf = 0
for row in H:
    a = np.array(row[1:])
    tightR = [r for r in R if abs(float(dot(a, r))) < 1e-7 * max(1, max(abs(x) for x in r))]
    ns = sympy.Matrix(tightR).nullspace()
    assert len(ns) == 1
    f = [Fraction(int(sympy.fraction(t)[0]), int(sympy.fraction(t)[1])) for t in ns[0]]
    if sum(float(x) * y for x, y in zip(f, a)) < 0:
        f = [-x for x in f]
    assert all(dot(f, r) >= 0 for r in R)
    assert normalise(f) in Pset, "facet of cone(R) is not a Shannon inequality"
    nf += 1
# witnesses
L = int(np.lcm.reduce(sl.cnt.astype(int)))
for r in R:
    w = D["wit"][r]
    if w[0] == "generic":
        _, m, d, T = w
        h = [0] * 64
        for S in MASKS:
            u = 0
            for i in range(N):
                if S >> i & 1: u |= T[i]
            h[S] = min(d, bin(u).count("1"))   # moment-curve points over Q
    else:
        p, pts, assign = w
        c = Config(pts, p)
        h = [0] + [c.rank(u) for u in [0]] * 0 + [None] * 63
        for S in MASKS:
            u = 0
            for i in range(N):
                if S >> i & 1: u |= assign[i]
            h[S] = c.rank(u)
    f = [Fraction(0)] * sl.d
    for S in MASKS:
        f[sl.idx[sl.key(S)]] += Fraction(h[S])
    f = [x / int(cn) for x, cn in zip(f, sl.cnt)]
    assert normalise(f) == r
print(f"OK: slice {D['sizes']} = cone of {len(R)} representable rays = Shannon slice "
      f"({len(P)} inequalities, {nf} facets)")

back = extreme_rays([tuple(int(x) for x in c) for c in Pset], sl.d)
assert set(back) == set(R)
print(f"cross-check: Shannon slice rays (H->V) coincide with the {len(R)} witnessed rays")
