"""Exact proof that alpha((C5^{v3})^{(x)2}) <= 99.

Let S be independent in G (x) G, G = C5^{v3}, w(x) = |S_x|.  For every 10-clique K of G,
w(K) <= 8 (see fiber_weight_ilp.py).  Every vertex lies in the same number c of 10-cliques
(G is vertex-transitive), so  sum_K w(K) = c |S|  and  #K = 125 c / 10.  If |S| = 100 then
sum_K w(K) = 8 #K, forcing w(K) = 8 for every 10-clique K.  The constant vector 0.8 solves
these equations; if the 10-clique incidence matrix N (rows = 10-cliques, columns = Z_5^3) has full
column rank 125, the solution is unique, contradicting integrality of w.  Hence |S| <= 99.

N has integer entries, so rank_Q(N) >= rank_{F_p}(N); we certify rank_{F_p}(N) = 125 with FLINT.
Usage: python rank_argument.py maxcliques10.txt   (cliques through 0 from cliques_G.cpp)
"""
import sys
import flint

def dec(c):
    return (c % 5, (c // 5) % 5, c // 25)
def code(v):
    return v[0] + 5 * v[1] + 25 * v[2]

cl0 = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip()]
print("10-cliques through 0:", len(cl0))
# check they are cliques of G and maximal-size 10
def adjG(a, b):
    A, B = dec(a), dec(b)
    return a != b and any((A[i] - B[i]) % 5 in (1, 4) for i in range(3))
assert all(len(c) == 10 and all(adjG(a, b) for a in c for b in c if a != b) for c in cl0)
allc = set()
for c in cl0:
    for t in range(125):
        tt = dec(t)
        allc.add(tuple(sorted(code(tuple((dec(v)[i] + tt[i]) % 5 for i in range(3))) for v in c)))
allc = sorted(allc)
print("all 10-cliques:", len(allc), " (= 125 *", len(cl0), "/ 10 :", 125 * len(cl0) // 10, ")")
# per-vertex counts must be equal
cnt = [0] * 125
for c in allc:
    for v in c:
        cnt[v] += 1
print("cliques per vertex: min", min(cnt), "max", max(cnt))
# rank over F_p of a generic-enough row subset: take all rows (dense 125-col matrix, ok)
for p in (101, 7):
    rows = []
    for c in allc[:: max(1, len(allc) // 4000)]:
        r = [0] * 125
        for v in c:
            r[v] = 1
        rows.append(r)
    M = flint.nmod_mat(rows, p)
    print(f"rank over F_{p} of {len(rows)} sampled rows: {M.rank()}")
