import itertools, random, sys
# D = digraph on V^2 with arc u->v iff exists i with (u_i, v_i) in E(T7).
# A set S in V^2 that admits an ordering with every earlier->later pair an arc of D gives a
# transitive tournament inside D, hence C(T7)^2 = C(D) >= |S|.
# Search: max induced acyclic subgraph of the "one-way arc" digraph (every distinct pair has >=1 arc).
sq = {(x * x) % 23 for x in range(1, 23)}
V = [int(a) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [0, 1, 2, 3, 9, 14, 18]
p = 23
E = {(a, b) for a in V for b in V if a != b and (b - a) % p in sq}
P = list(itertools.product(V, V))
n = len(P)
def arc(u, v):
    return any((u[i], v[i]) in E for i in range(2))
for a in range(n):
    for b in range(a + 1, n):
        assert arc(P[a], P[b]) or arc(P[b], P[a])
oneway = [[arc(P[a], P[b]) and not arc(P[b], P[a]) for b in range(n)] for a in range(n)]

def is_acyclic(S):
    S = list(S); indeg = {s: 0 for s in S}
    for a in S:
        for b in S:
            if oneway[a][b]:
                indeg[b] += 1
    Q = [s for s in S if indeg[s] == 0]; cnt = 0
    while Q:
        a = Q.pop(); cnt += 1
        for b in S:
            if oneway[a][b]:
                indeg[b] -= 1
                if indeg[b] == 0:
                    Q.append(b)
    return cnt == len(S)

random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
best = []
for trial in range(4000):
    order = list(range(n)); random.shuffle(order)
    S = []
    for v in order:
        if is_acyclic(S + [v]):
            S.append(v)
    # local improvement: try removing 1 and adding 2
    improved = True
    while improved:
        improved = False
        for r in list(S):
            T = [x for x in S if x != r]
            adds = [v for v in range(n) if v not in S and is_acyclic(T + [v])]
            for i in range(len(adds)):
                for j in range(i + 1, len(adds)):
                    if is_acyclic(T + [adds[i], adds[j]]):
                        S = T + [adds[i], adds[j]]; improved = True; break
                if improved: break
            if improved: break
    if len(S) > len(best):
        best = S[:]
        print(trial, len(best), sorted(P[x] for x in best), flush=True)
print("best", len(best))
