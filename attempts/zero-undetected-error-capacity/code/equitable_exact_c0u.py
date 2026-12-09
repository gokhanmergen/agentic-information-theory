"""Checks for 2026-12-08-claude-opus-5-5-equitable-independent-sets.md.

(1) For each test graph G (d-regular, N vertices) and the stated independent
    set I, verify exactly: I independent, |I| = alpha(G) (brute force where
    feasible), every vertex outside I has the same number lambda of
    neighbours in I, and lambda = d|I|/(N-|I|).
(2) For each such G and several rational eps, evaluate the one-letter Forney
    bound at P uniform on I directly from the definition
        F = sum_y (P W)(y) log2 1/P(S_y),  S_y = {x : W(y|x) > 0},
    with exact rational probabilities, and compare with the closed form
    log2|I| - eps*log2(lambda) and with the theta-type upper bound
    (1-eps) log2 theta + eps log2((N-theta)/d) at theta = |I|.
(3) Pentagon: exact 2-letter Forney rate of the Shannon code
    {(k,2k)} on W_eps(C5)^{x2} versus the closed form
    (1/2)log2 5 - eps + eps^2/2; plus the structural fact that every
    non-clean output is compatible with exactly two codewords.
(4) Dead-end data: first-order Forney slope of every maximum independent
    set of C5 x C5 (size 5) and of every 2-dim Z5-linear independent set of
    C5^{x4} (size 25); the minimum slope is 1 bit in both families.
"""
import itertools, math
from fractions import Fraction as Fr

def log2(x): return math.log2(x)

def noise_channel(adj, eps):
    N = len(adj)
    W = []
    for x in range(N):
        d = len(adj[x])
        row = {x: 1 - eps}
        for y in adj[x]:
            row[y] = row.get(y, 0) + eps / d
        W.append(row)
    return W

def forney(W, P):
    # sum_y (PW)(y) log2 1/P(S_y)
    outs = {}
    for x, px in P.items():
        for y, w in W[x].items():
            outs[y] = outs.get(y, 0) + px * w
    tot = 0.0
    for y, py in outs.items():
        if py == 0: continue
        S = sum(px for x, px in P.items() if W[x].get(y, 0) > 0)
        tot += float(py) * -log2(float(S))
    return tot

def kneser(n, k):
    V = list(itertools.combinations(range(n), k))
    idx = {v: i for i, v in enumerate(V)}
    adj = [[idx[u] for u in V if not set(u) & set(v)] for v in V]
    I = [idx[v] for v in V if 0 in v]
    return f"KG({n},{k})", adj, I

def rook(m):
    V = [(i, j) for i in range(m) for j in range(m)]
    idx = {v: t for t, v in enumerate(V)}
    adj = [[idx[u] for u in V if u != v and (u[0] == v[0] or u[1] == v[1])] for v in V]
    I = [idx[(i, i)] for i in range(m)]
    return f"Rook({m}x{m})", adj, I

def alpha_bruteforce(adj, limit):
    N = len(adj); A = [set(a) for a in adj]
    best = 0
    def rec(cands, size):
        nonlocal best
        if size + len(cands) <= best: return
        if not cands:
            best = max(best, size); return
        v = cands[0]
        rec([u for u in cands[1:] if u not in A[v]], size + 1)
        rec(cands[1:], size)
    rec(list(range(N)), 0)
    return best

def schlafli():
    # complement of the 10-regular graph H used in 2026-12-03-codex-scheduled.md
    from itertools import combinations
    idx6 = range(6)
    V = [(k, (i,)) for k in "ab" for i in idx6] + [("c", p) for p in combinations(idx6, 2)]
    def adjH(u, v):
        (a, s), (b, t) = sorted((u, v))
        if a == "c": return set(s).isdisjoint(t)
        if b == "c": return s[0] in t
        return a != b and s != t
    adj = [[j for j in range(27) if j != i and not adjH(V[i], V[j])] for i in range(27)]
    I = next(list(S) for S in itertools.combinations(range(27), 3)
             if all(b not in adj[a] for a, b in itertools.combinations(S, 2)))
    return "Schlafli", adj, I

ok = True
graphs = [kneser(5, 2), kneser(6, 2), kneser(7, 2), kneser(7, 3), kneser(8, 3), rook(3), rook(4), rook(5), schlafli()]
for name, adj, I in graphs:
    N = len(adj); d = len(adj[0])
    assert all(len(a) == d for a in adj), name
    Iset = set(I)
    assert all(not (set(adj[u]) & Iset) for u in I), name + " not independent"
    lam = {len(set(adj[y]) & Iset) for y in range(N) if y not in Iset}
    assert len(lam) == 1, (name, lam)
    lam = lam.pop()
    assert Fr(d * len(I), N - len(I)) == lam, name
    a = alpha_bruteforce(adj, None) if N <= 40 else None
    # C_0 of W_eps(G) is zero iff every two inputs share an output, i.e. diam(G) <= 2
    A = [set(r) | {x} for x, r in enumerate(adj)]
    diam2 = all(A[x] & A[z] for x in range(N) for z in range(N))
    if a is not None: assert a == len(I), (name, a)
    for eps in [Fr(1, 100), Fr(1, 10), Fr(1, 3), 1 - Fr(len(I), N)]:
        W = noise_channel(adj, eps)
        P = {x: Fr(1, len(I)) for x in I}
        F = forney(W, P)
        closed = log2(len(I)) - float(eps) * log2(lam)
        th = len(I)
        upper = (1 - float(eps)) * log2(th) + float(eps) * log2((N - th) / d)
        good = abs(F - closed) < 1e-12 and abs(upper - closed) < 1e-12
        ok &= good
    print(f"{name}: N={N} d={d} |I|={len(I)} alpha_bf={a} lambda={lam} C0=0:{diam2}  C0u = log2({len(I)}) - eps*log2({lam})  [{'OK' if good else 'FAIL'}]")

# (3) pentagon, 2 letters, Shannon code
q = 5
def small(v): return v % q in (0, 1, q - 1)
code = [(k, (2 * k) % q) for k in range(q)]
nclean_supp = {}
for y in itertools.product(range(q), repeat=2):
    S = [c for c in code if all(small(y[i] - c[i]) for i in range(2))]
    nclean_supp[y] = len(S)
assert sorted(nclean_supp.values()).count(1) == 5 and sorted(nclean_supp.values()).count(2) == 20
for eps in [Fr(1, 100), Fr(1, 10), Fr(1, 4), Fr(1, 2)]:
    W1 = {x: {x: 1 - eps, (x + 1) % q: eps / 2, (x - 1) % q: eps / 2} for x in range(q)}
    W2 = [None]
    rows = {}
    for c in code:
        r = {}
        for y0, p0 in W1[c[0]].items():
            for y1, p1 in W1[c[1]].items():
                r[(y0, y1)] = r.get((y0, y1), 0) + p0 * p1
        rows[c] = r
    tot = 0.0
    for y in itertools.product(range(q), repeat=2):
        py = sum(rows[c].get(y, 0) for c in code) / 5
        S = Fr(sum(1 for c in code if rows[c].get(y, 0) > 0), 5)
        if py: tot += float(py) * -log2(float(S))
    rate = tot / 2
    closed = 0.5 * log2(5) - float(eps) + float(eps) ** 2 / 2
    good = abs(rate - closed) < 1e-12; ok &= good
    print(f"pentagon eps={eps}: 2-letter Forney rate {rate:.9f} closed form {closed:.9f} [{'OK' if good else 'FAIL'}]")
e = 0.01
print(f"pentagon eps=1/100: lower {0.5*log2(5)-e+e*e/2:.6f}  theta-upper {0.5*log2(5)-e*log2((1+5**.5)/2):.6f}")

# (4) slopes
def slope(code, n):
    tot = 0.0
    for c in code:
        for i in range(n):
            for s in (1, -1):
                y = list(c); y[i] = (y[i] + s) % q
                tot += log2(sum(1 for d in code if all(small(y[j] - d[j]) for j in range(n))))
    return tot / (len(code) * 2 * n)
V2 = list(itertools.product(range(q), repeat=2))
def indep(S): return all(not all(small(a[i] - b[i]) for i in range(len(a))) for a, b in itertools.combinations(S, 2))
max2 = [S for S in itertools.combinations(V2, 5) if S[0] == (0, 0) or True]
max2 = [S for S in itertools.combinations(V2, 5) if indep(S)]
sl2 = sorted({round(slope(S, 2), 9) for S in max2})
print(f"C5^2: {len(max2)} maximum independent sets (size 5); Forney slopes {sl2}")
vecs = list(itertools.product(range(q), repeat=4)); seen = set(); sl4 = []
for u in vecs:
    for v in vecs:
        span = frozenset(tuple((a * u[i] + b * v[i]) % q for i in range(4)) for a in range(q) for b in range(q))
        if len(span) != 25 or span in seen: continue
        seen.add(span)
        if all(any(x in (2, 3) for x in dd) for dd in span if any(dd)):
            sl4.append(round(slope(span, 4), 9))
print(f"C5^4: {len(seen)} 2-dim subspaces, {len(sl4)} independent; Forney slopes {sorted(set(sl4))}")
ok &= min(sl2) == 1.0 and min(sl4) == 1.0
print("ALL OK" if ok else "SOME CHECK FAILED")
raise SystemExit(0 if ok else 1)
