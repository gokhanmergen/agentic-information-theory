"""Small tournaments versus the Körner–Simonyi conjecture C(T) = t(T).

Usage: python3 small_tournaments.py 6   (about 40 s)

(1) For T7 = Q23 restricted to {0,1,2,3,9,14,18}: computes t(T7) = 4 and the largest Sperner
    code in T7^2 (7 words; too small on its own, see t7_lower_bound.py and verify_t7_witness.py).
(2) For every isomorphism class of tournaments on n <= N vertices (1, 1, 2, 4, 12, 56 classes),
    searches for a GF(2) matrix M with M_vv = 1, M_uv = 0 for every arc (u, v), and
    rank M <= t(T). Such an M gives C(T) <= rank M by the Haemers-type argument behind Alon's
    Theorem 1.2: on a Sperner code S the matrix M^{(x)k} restricted to S is diagonal. Together
    with C(T) >= t(T), every tournament on at most 6 vertices then has C(T) = t(T).
"""
import itertools, sys

# (1) T7 = Paley(23) induced on {0,1,2,3,9,14,18}: t(T7) and a Sperner clique in T7^2
sq = {(x * x) % 23 for x in range(1, 23)}
V = [0, 1, 2, 3, 9, 14, 18]
E = {(a, b) for a in V for b in V if a != b and (b - a) % 23 in sq}
assert all(((a, b) in E) != ((b, a) in E) for a in V for b in V if a != b)

def is_transitive(S, E):
    # tournament on S is transitive iff outdegrees within S are distinct
    degs = sorted(sum((u, v) in E for v in S) for u in S)
    return degs == list(range(len(S)))

t = max(k for k in range(1, 8) for S in itertools.combinations(V, k) if is_transitive(S, E))
print("t(T7) =", t)

P = list(itertools.product(V, V))
def adj(u, v):
    if u == v:
        return False
    return any((u[i], v[i]) in E for i in range(2)) and any((v[i], u[i]) in E for i in range(2))
N = {p: {q for q in P if adj(p, q)} for p in P}
best = []
def bk(R, Pset, X):
    global best
    if not Pset and not X:
        if len(R) > len(best):
            best = R[:]
        return
    if len(R) + len(Pset) <= len(best):
        return
    pivot = max(Pset | X, key=lambda w: len(N[w] & Pset))
    for v in list(Pset - N[pivot]):
        bk(R + [v], Pset & N[v], X & N[v])
        Pset = Pset - {v}
        X = X | {v}
bk([], set(P), set())
print("max Sperner clique in T7^2:", len(best), sorted(best))

# (2) all tournaments on n<=6 vertices: exists GF(2) matrix M, M_vv=1, M_uv=0 for (u,v) in E, rank(M)=t(T)?
def rank_gf2(rows):
    rows = list(rows); r = 0
    for bit in range(len(rows)):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> bit & 1:
                rows[i] ^= rows[r]
        r += 1
    return r

def canon(n, Ed):
    return min(tuple(sorted((p[a], p[b]) for (a, b) in Ed)) for p in itertools.permutations(range(n)))

for n in range(1, int(sys.argv[1]) + 1):
    pairs = list(itertools.combinations(range(n), 2))
    seen = set(); bad = 0
    for bits in range(1 << len(pairs)):
        Ed = [(a, b) if bits >> k & 1 else (b, a) for k, (a, b) in enumerate(pairs)]
        c = canon(n, Ed)
        if c in seen:
            continue
        seen.add(c)
        Es = set(c)
        tt = max(k for k in range(1, n + 1) for S in itertools.combinations(range(n), k) if is_transitive(S, Es))
        free = [(u, v) for u in range(n) for v in range(n) if u != v and (u, v) not in Es]
        ok = False
        for fb in range(1 << len(free)):
            rows = [1 << u for u in range(n)]
            for k, (u, v) in enumerate(free):
                if fb >> k & 1:
                    rows[u] |= 1 << v
            if rank_gf2(rows) <= tt:
                ok = True
                break
        if not ok:
            bad += 1
    print(f"n={n}: iso classes={len(seen)}, classes with no GF(2) rank-t certificate={bad}")
