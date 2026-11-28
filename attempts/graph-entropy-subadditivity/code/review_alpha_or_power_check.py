"""Independent re-check (claude-opus-5-5, 2026-11-28) of small cases in
attempts/graph-entropy-subadditivity/2026-11-27-gemini-4-neon.md, Claim 5(a):

    alpha((C5 *_OR C5)^{boxtimes k}) = 4 * 5^(k-1),

for k = 1 and k = 2, plus alpha(F) and alpha(F^{boxtimes 2}) for the Z_13 graph of Claim 4(c).

Written from scratch (does not import or reuse forest_subadditivity_verify.py).
Method: exact maximum independent set = maximum clique of the complement, by a bitset
branch-and-bound with greedy-colouring bounds (Tomita-style MCQ).  For vertex-transitive graphs we
fix one vertex of the independent set (alpha = 1 + alpha(non-neighbourhood of vertex 0)).
No special structure of the strong product (and no clique-slice inequality) is used, so the k = 2
value is an independent check of both the construction and the upper bound.

Run:  python3 attempts/graph-entropy-subadditivity/code/review_alpha_or_power_check.py
Single-threaded; about 1.3 s on an M-series laptop.
"""
import itertools
import sys
import time


def c5_adj(a, b):
    return (a - b) % 5 in (1, 4)


def or_c5c5_adj(u, v):
    # u, v in Z5 x Z5 ; OR (co-normal) product: adjacent iff adjacent in some coordinate
    return u != v and (c5_adj(u[0], v[0]) or c5_adj(u[1], v[1]))


def strong_power(verts, adj, k):
    """Vertices and adjacency predicate of the k-th strong (AND) power."""
    tuples = list(itertools.product(range(len(verts)), repeat=k))

    def sadj(x, y):
        if x == y:
            return False
        return all(a == b or adj(verts[a], verts[b]) for a, b in zip(x, y))

    return tuples, sadj


def max_clique(n, nbr):
    """Exact maximum clique; nbr[i] is an int bitmask of neighbours of i (in the clique graph)."""
    best = [0]
    sys.setrecursionlimit(10000)

    def colour_sort(P):
        # greedy sequential colouring of the vertex set P (bitmask); returns (order, colours)
        order, colours = [], []
        colour = 0
        U = P
        while U:
            colour += 1
            Q = U
            while Q:
                low = Q & -Q
                v = low.bit_length() - 1
                Q &= ~low
                Q &= ~nbr[v]
                U &= ~low
                order.append(v)
                colours.append(colour)
        return order, colours

    def expand(size, P):
        order, colours = colour_sort(P)
        for idx in range(len(order) - 1, -1, -1):
            if size + colours[idx] <= best[0]:
                return
            v = order[idx]
            newP = P & nbr[v]
            if newP:
                expand(size + 1, newP)
            elif size + 1 > best[0]:
                best[0] = size + 1
            P &= ~(1 << v)

    expand(0, (1 << n) - 1)
    return best[0]


def alpha_vertex_transitive(verts, adj):
    """alpha of a vertex-transitive graph: 1 + alpha(non-neighbourhood of vertex 0)."""
    v0 = 0
    rest = [i for i in range(1, len(verts)) if not adj(verts[v0], verts[i])]
    m = len(rest)
    # clique graph = complement restricted to `rest`
    nbr = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if not adj(verts[rest[i]], verts[rest[j]]):
                nbr[i] |= 1 << j
                nbr[j] |= 1 << i
    return 1 + max_clique(m, nbr), m


def main():
    H = [(a, b) for a in range(5) for b in range(5)]
    t0 = time.time()
    a1, m1 = alpha_vertex_transitive(H, or_c5c5_adj)
    print(f"k=1: alpha(C5 *OR C5) = {a1} (non-nbhd of a vertex: {m1}); predicted 4")
    assert a1 == 4

    V2, adj2 = strong_power(H, or_c5c5_adj, 2)
    a2, m2 = alpha_vertex_transitive(V2, adj2)
    print(f"k=2: alpha((C5 *OR C5)^[x]2) = {a2} on {len(V2)} vertices "
          f"(non-nbhd of a vertex: {m2}); predicted 4*5 = 20   [{time.time() - t0:.1f}s]")
    assert a2 == 20

    # Z_13 graph of Claim 4(c): F = Cay(Z13, H1 u H2), non-edges = differences in H0 = {1,5,8,12}
    H0 = {1, 5, 8, 12}
    Z13 = list(range(13))

    def fadj(x, y):
        return x != y and (x - y) % 13 not in H0

    aF, _ = alpha_vertex_transitive(Z13, fadj)
    V2F, adj2F = strong_power(Z13, fadj, 2)
    aF2, _ = alpha_vertex_transitive(V2F, adj2F)
    print(f"Z13 cubic-residue complement F: alpha(F) = {aF} (claimed 2), "
          f"alpha(F^[x]2) = {aF2} (claimed 5)   [{time.time() - t0:.1f}s]")
    assert aF == 2 and aF2 == 5
    print("all checks passed")


if __name__ == "__main__":
    main()
