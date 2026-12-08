"""Exact check of alpha((G[co-K_w])^{strong n}) == max-weight independent set of G^{strong n}
with product weights w(u) = prod_j w[u_j], for small graphs, n in {1, 2}.

G[co-K_w]: vertex x replaced by w[x] pairwise NON-adjacent copies; (x,i)~(x',i') iff x~x' in G.
Exhaustive branch-and-bound (exact integer arithmetic). Prints one line per instance.
"""
import itertools, random
from functools import lru_cache

def strong_power(n_vert, adj, n):
    verts = list(itertools.product(range(n_vert), repeat=n))
    idx = {v: i for i, v in enumerate(verts)}
    nbr = [0] * len(verts)
    for a, u in enumerate(verts):
        for b, v in enumerate(verts):
            if a != b and all(u[j] == v[j] or adj[u[j]][v[j]] for j in range(n)):
                nbr[a] |= 1 << b
    return verts, nbr

def max_weight_indep(nbr, weight):
    N = len(nbr)
    best = [0]
    order = sorted(range(N), key=lambda i: -weight[i])
    def rec(cand, cur):
        if cur + sum(weight[i] for i in range(N) if cand >> i & 1) <= best[0]:
            return
        if cand == 0:
            best[0] = max(best[0], cur); return
        i = next(i for i in order if cand >> i & 1)
        rec(cand & ~nbr[i] & ~(1 << i), cur + weight[i])   # take i
        rec(cand & ~(1 << i), cur)                         # skip i
    rec((1 << N) - 1, 0)
    return best[0]

def blowup(n_vert, adj, w):
    verts = [(x, i) for x in range(n_vert) for i in range(w[x])]
    A = [[(a[0] != b[0] and adj[a[0]][b[0]]) for b in verts] for a in verts]
    return len(verts), A

def check(name, n_vert, edges, w, n):
    adj = [[False] * n_vert for _ in range(n_vert)]
    for a, b in edges:
        adj[a][b] = adj[b][a] = True
    gv, gn = strong_power(n_vert, adj, n)
    wt = [eval('*'.join(str(w[x]) for x in u)) for u in gv]
    lhs_w = max_weight_indep(gn, wt)
    hn, hA = blowup(n_vert, adj, w)
    hv, hnbr = strong_power(hn, hA, n)
    lhs_h = max_weight_indep(hnbr, [1] * len(hv))
    print(f"{name:24s} w={w} n={n}: alpha(H^n)={lhs_h}  alpha_w(G^n)={lhs_w}  {'OK' if lhs_h == lhs_w else 'MISMATCH'}")
    return lhs_h == lhs_w

C5 = [(i, (i + 1) % 5) for i in range(5)]
ok = True
for w in [(1,1,1,1,1), (2,1,1,1,1), (2,2,1,1,1), (2,1,2,1,1), (3,1,1,1,1)]:
    for n in (1, 2):
        ok &= check("C5", 5, C5, w, n)
random.seed(1)
for t in range(6):
    nv = random.choice([3, 4])
    E = [e for e in itertools.combinations(range(nv), 2) if random.random() < 0.5]
    w = tuple(random.choice([1, 2]) for _ in range(nv))
    for n in (1, 2):
        ok &= check(f"rand{t} E={E}", nv, E, w, n)
print("ALL OK" if ok else "FAILURE")
