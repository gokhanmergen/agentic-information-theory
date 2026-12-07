#!/usr/bin/env python3
"""Structural facts behind the rate-8/13 F2-linear scheme on F4 storage, and the N = 5 obstruction.

Part A (N = 4, code columns (1,0),(0,1),(1,1),(1,w)):
  A1. Relation space K(P) = (P_1 x ... x P_4) cap (F4^2 (x) C^perp); redundancy S(P) = dim K(P).
      K(V) = 0 and K(U) = <e1(x)h1, e2(x)h2, k3> (dim 3), with h1 = (1,1,1,0), h2 = (1,w,0,1).
  A2. Forcing: with U_1 = F2^2 and U_2 = F2 x wF2 fixed, list all plane pairs (P_3, P_4) with S = 3
      and say which are not F4-lines.
  A4. Each pair (V_i,V_j) is mapped onto (U_i,U_j) by a unique g in GL_2(F4) (table in the attempt).
  A3. Squeeze decodability depends only on the interference flags m_n: the 13 downloads have full
      rank iff no nonzero relation of K(U) lies in <m_1> x <m_2> x <m_3> x U_4.  Count: 27 x 14 = 378.
Part B (N = 5, all five points of PG(1,4), L = 2):
  B1. For every F2-subspace J of F4^2 (x) F4^2 = F2^8 with dim J <= 4:
      sum_n dim(J cap S_n) <= 7 unless J = Lambda (x) F4^2 for an F4-line Lambda, and then
      J cap S_n = Lambda (x) g_n for all n.
Exact integer arithmetic; standard library only.  Runtime about 5 s.
"""
import itertools
from collections import Counter

def fmul(x, y):
    a0, a1, b0, b1 = x & 1, x >> 1, y & 1, y >> 1
    return ((a0 & b0) ^ (a1 & b1)) | (((a0 & b1) ^ (a1 & b0) ^ (a1 & b1)) << 1)
O, I, w, w2 = 0, 1, 2, 3
def E(x0, x1): return x0 | (x1 << 2)          # vector in F4^2 as 4-bit int
def comp(v): return v & 3, v >> 2
def smul(s, v): a, b = comp(v); return E(fmul(s, a), fmul(s, b))
def span(vs):
    s = {0}
    for v in vs: s |= {x ^ v for x in s}
    return frozenset(s)
def rank(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
PLANES = sorted({span(c) for c in itertools.combinations(range(1, 16), 2)}, key=sorted)
LINES = [P for P in PLANES if all(smul(w, v) in P for v in P)]
assert len(PLANES) == 35 and len(LINES) == 5

# ---------------- Part A ----------------
G4 = [(1, 0), (0, 1), (1, 1), (1, w)]
# C^perp = {y in F4^4 : sum_n y_n g_n = 0} = {(al+be, al+w be, al, be)}
def relations(P):
    """all (p_1..p_4) in prod P_n with sum_n p_n (x) g_n = 0, i.e. (p_n) in F4^2 (x) C^perp"""
    out = []
    for p3 in P[2]:
        for p4 in P[3]:
            p1 = p3 ^ p4
            p2 = p3 ^ smul(w, p4)
            if p1 in P[0] and p2 in P[1]:
                out.append((p1, p2, p3, p4))
    return out
V = [span([E(I, O), E(O, I)]), span([E(I, O), E(O, w)]), span([E(I, I), E(I, w)]), span([E(w, O), E(I, I)])]
U = [span([E(I, O), E(O, I)]), span([E(I, O), E(O, w)]), span([E(I, O), E(w, w2)]), span([E(O, I), E(w, w)])]
KV, KU = relations(V), relations(U)
assert len(KV) == 1                       # only the zero relation: S_V = 0
assert len(KU) == 8                       # 2^3 relations: S_U = 3
e1h1 = (E(I, O), E(I, O), E(I, O), 0)    # (1,0) (x) (1,1,1,0)
e2h2 = (E(O, I), E(O, w), 0, E(O, I))    # (0,1) (x) (1,w,0,1)
k3 = (E(O, I), E(I, O), E(w, w2), E(w, w))
gen = [e1h1, e2h2, k3]
spanK = {tuple(a ^ b ^ c for a, b, c in zip(*[g if s else (0, 0, 0, 0) for g, s in zip(gen, sel)]))
         for sel in itertools.product((0, 1), repeat=3)}
assert spanK == set(KU)
print("A1: S_V = 0; K(U) = <e1(x)h1, e2(x)h2, k3>, dim 3")

U12 = U[:2]
hits = [(P3, P4) for P3 in PLANES for P4 in PLANES if len(relations(U12 + [P3, P4])) == 8]
nonline = [(a, b) for a, b in hits if a not in LINES and b not in LINES]
print(f"A2: with U_1, U_2 fixed: {len(hits)} plane pairs (P_3,P_4) reach S = 3; "
      f"{len(nonline)} with neither an F4-line; (U_3,U_4) among them: {(U[2], U[3]) in nonline}")
assert max(len(relations(U12 + [a, b])) for a in PLANES for b in PLANES) == 8   # S <= 3 given U_1,U_2

# A3: decodability of the squeeze depends only on m
def lift(n, v):
    c, d = G4[n]
    return smul(c, v) | (smul(d, v) << 4)
def nz(P): return sorted(x for x in P if x)
ok_m = []
for m in itertools.product(*(nz(U[n]) for n in range(3))):
    bad = any(all(r[n] in (0, m[n]) for n in range(3)) for r in KU if any(r))
    ok_m.append((m, not bad))
good_m = {m for m, ok in ok_m if ok}
full = 0
for l in itertools.product(*(nz(V[n]) for n in range(3))):
    for m in itertools.product(*(nz(U[n]) for n in range(3))):
        rows = []
        for n in range(3):
            v1 = min(x for x in V[n] if x not in (0, l[n])); u1 = min(x for x in U[n] if x not in (0, m[n]))
            rows += [lift(n, l[n]), lift(n, m[n]) << 8, lift(n, v1) | (lift(n, u1) << 8)]
        rows += [lift(3, x) for x in nz(V[3])[:2]] + [lift(3, x) << 8 for x in nz(U[3])[:2]]
        r = rank(rows)
        assert (r == 13) == (m in good_m)
        full += r == 13
print(f"A3: admissible interference flags m: {len(good_m)} of 27; full-rank flag choices {full} = 27 x {len(good_m)}")


# A4: for every server pair, the elements g of GL_2(F4) (row vector times matrix [[a,b],[c,d]])
#     with g V_i = U_i and g V_j = U_j
GL = [g for g in itertools.product(range(4), repeat=4) if fmul(g[0], g[3]) ^ fmul(g[1], g[2])]
assert len(GL) == 180
def act(g, v):
    a, b, c, d = g; x0, x1 = comp(v)
    return E(fmul(x0, a) ^ fmul(x1, c), fmul(x0, b) ^ fmul(x1, d))
EXPECT = {(0, 1): (1, 0, 0, 1), (0, 2): (0, 1, 1, 1), (0, 3): (1, 1, 1, 0),
          (1, 2): (0, w, w2, 1), (1, 3): (1, w, w2, 0), (2, 3): (0, w2, w, 0)}
for (i, j), gexp in EXPECT.items():
    gs = [g for g in GL if frozenset(act(g, x) for x in V[i]) == U[i] and frozenset(act(g, x) for x in V[j]) == U[j]]
    assert gs == [gexp], ((i, j), gs)
print("A4: each pair (V_i,V_j) is mapped to (U_i,U_j) by a unique g in GL_2(F4), as tabulated")

# ---------------- Part B ----------------
G5 = [(1, 0), (0, 1), (1, 1), (1, w), (1, w2)]
def lift5(n, v):
    c, d = G5[n]
    return smul(c, v) | (smul(d, v) << 4)
S5 = [span([lift5(n, x) for x in (1, 2, 4, 8)]) for n in range(5)]
LINEJ = {span([lift5(n, x) for n in range(5) for x in L]): L for L in LINES}
assert all(len(J) == 16 for J in LINEJ)
def subspaces(n, k):
    for piv in itertools.combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(piv) for j in range(p + 1, n) if j not in piv]
        for bits in range(1 << len(free)):
            rows = [1 << p for p in piv]
            for t, (i, j) in enumerate(free):
                if bits >> t & 1: rows[i] |= 1 << j
            yield rows
worst = 0; total = 0
for k in range(5):
    for rows in subspaces(8, k):
        J = span(rows); total += 1
        e = [rank([x for x in J if x in S5[n]]) for n in range(5)]
        if J in LINEJ:
            L = LINEJ[J]
            assert all(set(x for x in J if x in S5[n]) == {lift5(n, y) for y in L} for n in range(5))
            assert sum(e) == 10
        else:
            worst = max(worst, sum(e))
print(f"B1: {total} subspaces of dim <= 4 checked; max sum_n dim(J cap S_n) off the 5 line-type J = {worst}")
assert worst == 7
print("ALL STRUCTURE CHECKS PASS")
