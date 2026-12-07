#!/usr/bin/env python3
"""Independent referee check of the (N,K,T,M)=(4,2,2,2) F2-over-F4 PIR scheme.

Written from the *mathematical description* in
attempts/pir-coded-collusion-capacity/2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md
only (template tables, flag table, seed law, demand-2 rule).  Nothing is imported
or copied from the attempt's verifiers.

Model (as in the frozen Lean `HasMDSTPIRRate`): file m is W[m][l][r] in F4,
l in {0,1} (L=2 rows), r in {0,1} (K=2).  Server j stores, for each file m and row l,
s_j(m)[l] = sum_r W[m][l][r] G[r][j], with G columns (1,0),(0,1),(1,1),(1,w).
A query is an F2-subspace R of pairs (w,w') in F4^2 x F4^2; the server returns the
bits Tr(w . s_j(W1)) + Tr(w' . s_j(W2)) for a canonical basis of R.

Checks (all exhaustive over the 6 * 180 * 180 = 194400 seeds and both demands):
  * templates are subspaces of the claimed dimensions; flags lie in the planes;
  * answer is a function of (query, own storage)  [by construction; also tested];
  * zero-error decoding: the 8 coordinate functionals of the demanded file lie in the
    F2-span of the downloaded functionals (equivalent to zero-error by linearity);
    plus a direct end-to-end simulation with an explicit decoder on random databases;
  * T=2 privacy: for every pair and every single server, the multiset of observed
    query tuples over seeds is identical for demand 1 and demand 2;
  * rate = 8 / (sum of answer bits) = 8/13.
Run:  nice -n 10 python3 referee_8_13_independent.py
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction

# ---------------- F4 as F2[x]/(x^2+x+1); element c0 + c1*x encoded as c0 | (c1<<1)
def f4_mul(a, b):
    # polynomial multiplication over F2, then reduce x^2 = x + 1
    p = 0
    for i in range(2):
        if (b >> i) & 1:
            p ^= a << i
    if p & 4:
        p ^= 0b111
    return p

ZERO, ONE, W, W2 = 0, 1, 2, 3
assert f4_mul(W, W) == W2 and f4_mul(W, W2) == ONE and f4_mul(W2, W2) == W

def tr(z):
    s = z ^ f4_mul(z, z)
    assert s in (0, 1)
    return s

# vectors in F4^2 as tuples; index = v0 + 4*v1
VEC = [(a, b) for b in range(4) for a in range(4)]
IDX = {v: i for i, v in enumerate(VEC)}

def dot(u, v):
    return f4_mul(u[0], v[0]) ^ f4_mul(u[1], v[1])

def vec_add(u, v):
    return (u[0] ^ v[0], u[1] ^ v[1])

def rowvec_times(w, g):  # w (1x2) times g (2x2), g = ((g00,g01),(g10,g11))
    return tuple(f4_mul(w[0], g[0][j]) ^ f4_mul(w[1], g[1][j]) for j in range(2))

def det(g):
    return f4_mul(g[0][0], g[1][1]) ^ f4_mul(g[0][1], g[1][0])

GL = [((a, b), (c, d)) for a, b, c, d in itertools.product(range(4), repeat=4)
      if det(((a, b), (c, d))) != 0]
assert len(GL) == 180
GTAB = [[IDX[rowvec_times(VEC[i], g)] for i in range(16)] for g in GL]

# ---------------- storage and lifted functionals
G = [[1, 0, 1, 1],
     [0, 1, 1, W]]

def stored(Wdb, j, m):
    return tuple(f4_mul(Wdb[m][l][0], G[0][j]) ^ f4_mul(Wdb[m][l][1], G[1][j]) for l in range(2))

def answer_bit(Wdb, j, w, wp):
    # depends only on server j's stored content and the query vector (w,w')
    return tr(dot(w, stored(Wdb, j, 0))) ^ tr(dot(wp, stored(Wdb, j, 1)))

# database bit k (0..15): file m = k//8, row l = (k//4)%2, coord r = (k//2)%2, bit = k%2
def unit_db(k):
    Wdb = [[[0, 0], [0, 0]], [[0, 0], [0, 0]]]
    m, l, r, b = k // 8, (k // 4) % 2, (k // 2) % 2, k % 2
    Wdb[m][l][r] = 1 << b
    return Wdb

UNITS = [unit_db(k) for k in range(16)]
ZERO_VEC = (0, 0)
# LIFT[j][(vi, ui)] = 16-bit mask of the functional (v,u) at server j on the database
LIFTA = [[sum(answer_bit(UNITS[k], j, VEC[vi], ZERO_VEC) << k for k in range(16))
          for vi in range(16)] for j in range(4)]
LIFTB = [[sum(answer_bit(UNITS[k], j, ZERO_VEC, VEC[ui]) << k for k in range(16))
          for ui in range(16)] for j in range(4)]
# sanity: linearity of the lift (answer bit on random db = parity of mask & db bits)
def db_bits(Wdb):
    return sum(((Wdb[k // 8][(k // 4) % 2][(k // 2) % 2] >> (k % 2)) & 1) << k for k in range(16))

rng = random.Random(20261206)
for _ in range(2000):
    Wdb = [[[rng.randrange(4) for _ in range(2)] for _ in range(2)] for _ in range(2)]
    j, vi, ui = rng.randrange(4), rng.randrange(16), rng.randrange(16)
    lhs = answer_bit(Wdb, j, VEC[vi], VEC[ui])
    rhs = bin((LIFTA[j][vi] ^ LIFTB[j][ui]) & db_bits(Wdb)).count("1") & 1
    assert lhs == rhs

# ---------------- templates (from the attempt's tables, demand 1)
def span_f2(gens):
    S = {ZERO_VEC}
    for gv in gens:
        S |= {vec_add(s, gv) for s in S}
    return S

Vgen = [[(1, 0), (0, 1)], [(1, 0), (0, W)], [(1, 1), (1, W)], [(W, 0), (1, 1)]]
Ugen = [[(1, 0), (0, 1)], [(1, 0), (0, W)], [(1, 0), (W, W2)], [(0, 1), (W, W)]]
VS = [span_f2(g) for g in Vgen]
US = [span_f2(g) for g in Ugen]
assert all(len(s) == 4 for s in VS + US), "planes must be F2-2-dimensional"

FLAGS = [  # (l1,l2,l3), (m1,m2,m3)
    ([(1, 0), (1, 0), (0, W2)], [(0, 1), (1, W), (1, 0)]),
    ([(1, 0), (0, W), (1, 1)], [(0, 1), (1, W), (W2, W2)]),
    ([(0, 1), (1, W), (1, W)], [(1, 0), (0, W), (W, W2)]),
    ([(0, 1), (1, W), (1, 1)], [(1, 0), (1, 0), (W2, W2)]),
    ([(1, 1), (1, 0), (0, W2)], [(1, 1), (1, 0), (1, 0)]),
    ([(1, 1), (0, W), (1, W)], [(1, 1), (0, W), (W, W2)]),
]

def kernel_functional(plane, ker):
    assert ker in plane and ker != ZERO_VEC, "flag not a nonzero vector of its plane"
    return {v: (0 if v in (ZERO_VEC, ker) else 1) for v in plane}

TEMPL = []  # TEMPL[t][n] = list of (vi, ui) elements of R^t_n
for t, (ls, ms) in enumerate(FLAGS):
    row = []
    for n in range(4):
        if n == 3:
            R = [(IDX[v], IDX[u]) for v in VS[3] for u in US[3]]
        else:
            lam = kernel_functional(VS[n], ls[n])
            mu = kernel_functional(US[n], ms[n])
            R = [(IDX[v], IDX[u]) for v in VS[n] for u in US[n] if lam[v] == mu[u]]
        # closure under addition
        Rs = set(R)
        for (a, b), (c, d) in itertools.product(R, R):
            assert (IDX[vec_add(VEC[a], VEC[c])], IDX[vec_add(VEC[b], VEC[d])]) in Rs
        assert len(R) == (16 if n == 3 else 8)
        row.append(R)
    TEMPL.append(row)

# ---------------- F2 linear algebra on bitmasks
def insert(basis, x):
    """basis: dict pivot->vector (reduced on pivot). returns True if x was new."""
    for p in sorted(basis, reverse=True):
        if (x >> p) & 1:
            x ^= basis[p]
    if x == 0:
        return False
    basis[x.bit_length() - 1] = x
    return True

def in_span(basis, x):
    for p in sorted(basis, reverse=True):
        if (x >> p) & 1:
            x ^= basis[p]
    return x == 0

FILE_COORDS = [[1 << k for k in range(8 * m, 8 * m + 8)] for m in range(2)]

def query(t, gi, hi, n, demand):
    gt, ht = GTAB[gi], GTAB[hi]
    if demand == 0:
        elems = [(gt[v], ht[u]) for v, u in TEMPL[t][n]]
    else:  # file parts exchanged
        elems = [(ht[u], gt[v]) for v, u in TEMPL[t][n]]
    return elems

def qkey(elems):
    return sum(1 << (a * 16 + b) for a, b in elems)

def main():
    fails = 0
    bits_total = None
    views = {d: {S: Counter() for S in
                 [(i,) for i in range(4)] + list(itertools.combinations(range(4), 2))}
             for d in (0, 1)}
    nseeds = 0
    for t in range(6):
        for gi in range(180):
            for hi in range(180):
                nseeds += 1
                for d in (0, 1):
                    keys = []
                    basis = {}
                    bits = 0
                    for n in range(4):
                        el = query(t, gi, hi, n, d)
                        k = qkey(el)
                        assert bin(k).count("1") == len(el)  # image is injective
                        keys.append(k)
                        nb = {}
                        for a, b in el:
                            f = LIFTA[n][a] ^ LIFTB[n][b]
                            insert(nb, f)
                            insert(basis, f)
                        # answer length = F2-dimension of the query subspace (|R| = 2^dim)
                        bits += len(el).bit_length() - 1
                        assert len(nb) == len(el).bit_length() - 1, "lift not injective"

                    if bits_total is None:
                        bits_total = bits
                    assert bits == bits_total
                    if not all(in_span(basis, c) for c in FILE_COORDS[d]):
                        fails += 1
                    for S in views[d]:
                        views[d][S][tuple(keys[i] for i in S)] += 1
    print("seeds:", nseeds)
    print("answer bits per seed (sum of query dimensions):", bits_total)
    print("decoding failures:", fails)
    ok_priv = True
    for S in views[0]:
        eq = views[0][S] == views[1][S]
        ok_priv &= eq
        print("view", S, "distinct views", len(views[0][S]), "equal under demands:", eq)
    print("rate:", Fraction(8, bits_total))
    return fails == 0 and ok_priv and bits_total == 13

def end_to_end(trials=300):
    """Explicit decoder + direct server computation on random databases."""
    bad = 0
    for _ in range(trials):
        t, gi, hi, d = rng.randrange(6), rng.randrange(180), rng.randrange(180), rng.randrange(2)
        Wdb = [[[rng.randrange(4) for _ in range(2)] for _ in range(2)] for _ in range(2)]
        rows, ans = [], []
        for n in range(4):
            el = query(t, gi, hi, n, d)
            # canonical basis: greedy over sorted elements (any fixed rule works)
            nb, chosen = {}, []
            for a, b in sorted(el):
                if insert(nb, LIFTA[n][a] ^ LIFTB[n][b]):
                    chosen.append((a, b))
            for a, b in chosen:
                rows.append(LIFTA[n][a] ^ LIFTB[n][b])
                ans.append(answer_bit(Wdb, n, VEC[a], VEC[b]))
        # solve: express each coordinate of file d as combination of rows (track combos)
        piv = {}
        for i, r in enumerate(rows):
            comb = 1 << i
            for p in sorted(piv, reverse=True):
                if (r >> p) & 1:
                    r ^= piv[p][0]; comb ^= piv[p][1]
            if r:
                piv[r.bit_length() - 1] = (r, comb)
        rec = 0
        for k, c in enumerate(FILE_COORDS[d]):
            x, comb = c, 0
            for p in sorted(piv, reverse=True):
                if (x >> p) & 1:
                    x ^= piv[p][0]; comb ^= piv[p][1]
            assert x == 0
            bit = 0
            for i in range(len(rows)):
                if (comb >> i) & 1:
                    bit ^= ans[i]
            rec |= bit << k
        truth = (db_bits(Wdb) >> (8 * d)) & 0xFF
        bad += rec != truth
    print("end-to-end random trials:", trials, "wrong decodes:", bad)
    return bad == 0

if __name__ == "__main__":
    ok = main() and end_to_end()
    print("ALL CHECKS PASS" if ok else "FAILURE")
    sys.exit(0 if ok else 1)
