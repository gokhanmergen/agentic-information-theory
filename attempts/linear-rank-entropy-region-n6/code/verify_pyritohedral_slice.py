"""Exact checks for the 2026-12-08 claude-opus-5-5 pyritohedral-slice attempt.

Claim 1: the transitive subgroups of S6 induce exactly ten distinct fixed spaces on
         2^[6] (up to relabelling), with the listed group orders.
Claim 2: the pyritohedral group Th = C2 wr C3 (order 24) has a fixed vector r whose lift
         satisfies every inequality obtained from Shannon, DFZ's complete five-variable list,
         and conditional Ingleton on deletions/contractions/mergers, and is an extreme ray of
         the resulting outer bound, yet violates an exact one-common-information inequality.
Pure stdlib, exact integer/rational arithmetic only. Run from the repository root.
"""
import itertools, json
from fractions import Fraction
from pathlib import Path
from verify_dihedral_five_variable import INEQUALITIES
from verify_symmetric_phase_transition import shannon_ineqs_full, cond_ingleton_dict, rank_exact_rat

N = 6
def mul(a, b): return tuple(a[b[i]] for i in range(N))
def closure(gens):
    G = {tuple(range(N))}; fr = [tuple(range(N))]
    while fr:
        nf = []
        for g in fr:
            for s in gens:
                h = mul(s, g)
                if h not in G: G.add(h); nf.append(h)
        fr = nf
    return frozenset(G)
def act(g, m): return sum(1 << g[i] for i in range(N) if m >> i & 1)
def subset_orbits(G):
    seen = set(); out = []
    for m in range(1, 64):
        if m in seen: continue
        o = sorted({act(g, m) for g in G}); seen |= set(o); out.append(o)
    return out

# ---------- Claim 1 ----------
perms = list(itertools.permutations(range(N)))
def ctype(p):
    seen = set(); ct = []
    for i in range(N):
        if i in seen: continue
        j = i; l = 0
        while j not in seen: seen.add(j); j = p[j]; l += 1
        ct.append(l)
    return tuple(sorted(ct))
reps = {}
for p in perms: reps.setdefault(ctype(p), p)
subs = {closure([a, b]) for a in reps.values() for b in perms}
trans = [G for G in subs if len({g[0] for g in G}) == N]
# completeness: the 2-generated transitive subgroups found here fall into 16 conjugacy classes,
# which is the known number of transitive groups of degree 6, so no transitive group is missed
def inv(p): return tuple(sorted(range(N), key=lambda i: p[i]))
conj = {min(tuple(sorted(mul(mul(s, g), inv(s)) for g in G)) for s in perms) for G in trans}
assert len(conj) == 16 and sorted(len(c) for c in conj) == [6, 6, 12, 12, 18, 24, 24, 24, 36, 36, 48, 60, 72, 120, 360, 720]
classes = {}
for G in trans:
    part = tuple(tuple(o) for o in subset_orbits(G))
    can = min(tuple(sorted(tuple(sorted(act(p, m) for m in o)) for o in part)) for p in perms)
    classes.setdefault(can, set()).add(len(G))
table = sorted((len(k), tuple(sorted(v))) for k, v in classes.items())
print("Claim 1: fixed-space classes of transitive subgroups (dim, group orders):")
for row in table: print("   ", row)
assert table == [(6, (120, 360, 720)), (7, (60,)), (9, (18, 36, 72)), (9, (24, 48)), (10, (24,)),
                 (10, (24,)), (11, (12,)), (12, (12,)), (13, (6,)), (15, (6,))]

# ---------- Claim 2 ----------
Th = closure([(0, 1, 2, 3, 5, 4), (1, 4, 3, 5, 0, 2)])
assert len(Th) == 24
orbs = subset_orbits(Th)
assert len(orbs) == 10
cert = json.loads(Path(__file__).with_name("pyritohedral_slice_cert.json").read_text())
r = cert["ray"]
h = [0] * 64
for j, o in enumerate(orbs):
    for m in o: h[m] = r[j]

def mi(l, rr, g=0):
    c = {}
    for m, a in ((l | g, 1), (rr | g, 1), (l | rr | g, -1), (g, -1)):
        if m: c[m] = c.get(m, 0) + a
    return c
def dfz(num, mp, given):
    left, right = INEQUALITIES[num]; c = {}
    for expr, sg in ((right, 1), (left, -1)):
        for t in expr.split():
            co = 1
            if t[0].isdigit(): co = int(t[0]); t = t[1:]
            ms = [sum(mp[x] for x in grp) for grp in t.split("/")] + [0]
            for m, a in mi(ms[0], ms[1], ms[2] | given).items(): c[m] = c.get(m, 0) + sg * co * a
    return c
forms = list(shannon_ineqs_full(6))
labels = [1 << i for i in range(6)]
minors = []
for i in range(6):
    rest = [l for j, l in enumerate(labels) if j != i]
    minors += [(rest, 0), (rest, 1 << i)]
for i, j in itertools.combinations(range(6), 2):
    minors.append(([l for k, l in enumerate(labels) if k not in (i, j)] + [(1 << i) | (1 << j)], 0))
for groups, given in minors:
    for perm in itertools.permutations(groups):
        mp = dict(zip("ABCDE", perm))
        for num in INEQUALITIES: forms.append(dfz(num, mp, given))
for assign in itertools.product(range(6), repeat=6):
    g = [0] * 6
    for i, a in enumerate(assign): g[a] |= 1 << i
    if all(g[:4]): forms.append(cond_ingleton_dict(g[0], g[1], g[2], g[3], g[4]))
def ev(c): return sum(a * h[m] for m, a in c.items())
vals = [ev(c) for c in forms]
assert min(vals) >= 0
print(f"Claim 2a: lifted r satisfies all {len(forms)} individual minor-derived inequalities (min slack {min(vals)})")
idx = {m: j for j, o in enumerate(orbs) for m in o}
tight = set()
for c, v in zip(forms, vals):
    if v == 0:
        w = [0] * 10
        for m, a in c.items(): w[idx[m]] += a
        if any(w): tight.add(tuple(w))
rk = rank_exact_rat([list(t) for t in tight], 10)
assert rk == 9
print(f"Claim 2b: r is an extreme ray of the orbit-summed outer bound (tight rank {rk} = dim-1)")
# 1-CI certificate: Z = V_A cap V_B as label 6 (bit 64)
A, B = cert["A"], cert["B"]
tot = {}
for terms, y in cert["support"]:
    y = Fraction(y); assert y > 0
    e = dict((int(m), a) for m, a in terms)
    assert e in shannon_ineqs_full(7)
    for m, a in e.items(): tot[m] = tot.get(m, 0) + y * a
Q = [{A | 64: 1, A: -1}, {B | 64: 1, B: -1}, {64: 1, A: -1, B: -1, A | B: 1}]
for lam, q in zip(cert["lam"], Q):
    for m, a in q.items(): tot[m] = tot.get(m, 0) + Fraction(lam) * a
assert all(v == 0 for m, v in tot.items() if m & 64)
c6 = {m: v * cert["scale"] for m, v in tot.items() if v}
assert all(v.denominator == 1 for v in c6.values())
assert sorted((m, int(v)) for m, v in c6.items()) == [tuple(x) for x in cert["c"]]
val = sum(int(v) * h[m] for m, v in c6.items())
assert val < 0
print(f"Claim 2c: exact 1-CI certificate ({len(cert['support'])} elemental 7-variable Shannon terms, Z = V_{A} cap V_{B}); value on lifted r = {val} < 0")
print("ALL CHECKS PASSED")
