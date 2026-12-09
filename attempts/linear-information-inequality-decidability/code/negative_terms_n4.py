"""Minimal number of negative coefficients in a non-Shannon 4-variable inequality.

Exact-arithmetic certificates (fractions.Fraction) for:
 (A) OUTER: an explicit valid inequality c5 = ZY + (nonnegative integer comb. of
     elemental Shannon inequalities) whose coefficient vector has exactly 5 negative
     entries and which is negative on the polymatroid V^{12} (so it is non-Shannon).
 (B) INNER: for every set N of at most 4 nonempty subsets of [4] and every one of the
     six Ingleton-violating extreme polymatroids V^{ij}, a rational g satisfying all
     elemental Shannon and all six Ingleton inequalities with g(S) <= V(S) off N and
     g(T) >= V(T) on N.  (LP via scipy/HiGHS, then rationalized and re-checked exactly.)
 (C) each V^ij is an extreme ray of Gamma_4 (14 independent tight elemental inequalities).
Run: python3 negative_terms_n4.py      (about 1-2 minutes)
"""
import itertools, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

n = 4
subs = list(range(1, 1 << n)); idx = {m: i for i, m in enumerate(subs)}; D = len(subs); full = (1 << n) - 1
name = lambda m: ''.join(str(i + 1) for i in range(n) if m >> i & 1)

def vec(terms):
    v = [0] * D
    for c, m in terms:
        if m: v[idx[m]] += c
    return v
def add(*vs): return [sum(x) for x in zip(*vs)]
def scal(a, v): return [a * x for x in v]
def I(a, b, c=0): return vec([(1, a | c), (1, b | c), (-1, a | b | c), (-1, c)])
dot = lambda u, v: sum(x * y for x, y in zip(u, v))

elem, elem_names = [], []
for i in range(n):
    elem.append(vec([(1, full), (-1, full & ~(1 << i))])); elem_names.append(f"H({i+1}|rest)")
for i, j in itertools.combinations(range(n), 2):
    rest = [k for k in range(n) if k not in (i, j)]
    for r in range(len(rest) + 1):
        for K in itertools.combinations(rest, r):
            c = sum(1 << k for k in K)
            elem.append(I(1 << i, 1 << j, c)); elem_names.append(f"I({i+1};{j+1}|{name(c)})")
def ZY(A, B, C, Dd):  # 2I(C;D) <= I(A;B)+I(A;CD)+3I(C;D|A)+I(C;D|B)
    return add(I(A, B), I(A, C | Dd), scal(3, I(C, Dd, A)), I(C, Dd, B), scal(-2, I(C, Dd)))
def ingleton(a, b):
    c, d = [k for k in range(n) if k not in (a, b)]
    A, B, C, Dd = 1 << a, 1 << b, 1 << c, 1 << d
    return add(I(A, B, C), I(A, B, Dd), I(C, Dd), scal(-1, I(A, B)))
pairs = list(itertools.combinations(range(n), 2))
ings = [ingleton(a, b) for a, b in pairs]
def Vray(a, b):
    h = [0] * D
    for m in subs:
        h[idx[m]] = {1: 2, 2: 3, 3: 4, 4: 4}[bin(m).count('1')]
    h[idx[(1 << a) | (1 << b)]] = 4
    return h
Vs = [Vray(a, b) for a, b in pairs]
for h in Vs:
    assert all(dot(e, h) >= 0 for e in elem)
    assert min(dot(g, h) for g in ings) == -1

# ---------------- (A) outer certificate ----------------
zys = [ZY(*[1 << x for x in p]) for p in itertools.permutations(range(n))]
gens = np.array(zys + elem, dtype=float); G = len(gens)
N5 = [idx[m] for m in (0b0001, 0b0010, 0b0111, 0b1011, 0b1100)]   # {1},{2},{123},{124},{34}
V34 = Vs[5]   # h(34)=4; violates the Ingleton instance with negatives 1,2,34,123,124
notN = [s for s in range(D) if s not in N5]
r = linprog(gens @ np.array(V34, float), A_ub=np.array([-gens[:, s] for s in notN]), b_ub=np.zeros(len(notN)),
            A_eq=np.ones((1, G)), b_eq=[1], bounds=[(0, None)] * G, method='highs')
assert r.status == 0 and r.fun < 0
w = r.x / max(r.x[:len(zys)])           # scale largest ZY multiplier to 1
wq = [Fr(x).limit_denominator(64) for x in w]
c5 = [0] * D
for coef, g in zip(wq, zys + elem):
    if coef: c5 = add(c5, scal(coef, g))
den = 1
for x in c5: den = den * x.denominator // np.gcd(den, x.denominator) if isinstance(x, Fr) else den
c5 = [int(x * den) for x in c5]; wq = [x * den for x in wq]
assert all(x >= 0 for x in wq)
assert c5 == [int(x) for x in [sum(wq[t] * (zys + elem)[t][s] for t in range(G)) for s in range(D)]]
negs = [name(subs[s]) for s in range(D) if c5[s] < 0]
print("(A) c5 =", ' '.join(f"{c5[s]:+d}h{name(subs[s])}" for s in range(D) if c5[s]))
print("    negative support:", negs, " value on V^34:", dot(c5, V34))
print("    = sum of", sum(1 for t in range(len(zys)) if wq[t]), "ZY instances (multipliers", [str(wq[t]) for t in range(len(zys)) if wq[t]], ") +",
      sum(1 for t in range(len(zys), G) if wq[t]), "elemental terms")
assert len(negs) == 5 and dot(c5, V34) < 0

# ---------------- (B) inner certificates ----------------
cone = np.array(elem + ings, dtype=float)
cnt = 0
for k in range(1, 5):
    for N in itertools.combinations(range(D), k):
        for h in Vs:
            sg = [-1 if s in N else 1 for s in range(D)]
            Aub = np.vstack([-cone, np.diag(sg).astype(float)])
            bub = np.concatenate([np.zeros(len(cone)), np.array([sg[s] * h[s] for s in range(D)], float)])
            rr = linprog(np.ones(D), A_ub=Aub, b_ub=bub, bounds=[(0, None)] * D, method='highs')
            assert rr.status == 0, (k, N)
            g = [Fr(x).limit_denominator(1000) for x in rr.x]
            ok = all(dot(e, g) >= 0 for e in elem + ings) and all(sg[s] * (h[s] - g[s]) >= 0 for s in range(D))
            assert ok, ("exact check failed", N)
            cnt += 1
print(f"(B) {cnt} exact inner certificates (all |N|<=4, all six V^ij): OK")

# ---------------- (C) the six V^ij are extreme rays of Gamma_4 ----------------
for h in Vs:
    tight = np.array([e for e in elem if dot(e, h) == 0], float)
    assert np.linalg.matrix_rank(tight) == D - 1
print("(C) each V^ij has 14 linearly independent tight elemental inequalities: extreme rays of Gamma_4")
print("    (Matus-Studeny 1995: they are the only extreme rays of Gamma_4 violating Ingleton)")
