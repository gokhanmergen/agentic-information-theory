"""Sanity check of the Hoffman-tight examples in Corollary 3 of
2026-12-06-claude-opus-5-5-general-no-free-lunch.md.

For each graph: m vertices, degree k, least adjacency eigenvalue s, Hoffman ratio
H = m(-s)/(k-s), independence number alpha (exact, via max clique of the complement), and
beta = 1/|s| (the separation constant of the representation Gram = I - A/s).
Corollary 3 needs Theta(G) = H and s < -1.  When alpha = H this is automatic
(alpha <= Theta <= theta <= H).  For Paley graphs of non-square order alpha < H = sqrt(q);
there Theta = sqrt(q) is Lovasz's theorem for vertex-transitive self-complementary graphs.

Floating-point output only; it checks the arithmetic of the examples, it proves nothing new.
Run: python3 hoffman_examples.py
"""
import itertools

import networkx as nx
import numpy as np


def paley(q):
    sq = {(x * x) % q for x in range(1, q)}
    return nx.Graph([(a, b) for a in range(q) for b in range(a + 1, q) if (a - b) % q in sq])


def paley9():
    # GF(9) = Z3[i], i^2 = -1; nonzero squares
    el = [(a, b) for a in range(3) for b in range(3)]
    mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    sq = {mul(x, x) for x in el if x != (0, 0)}
    G = nx.Graph()
    G.add_nodes_from(el)
    for x, y in itertools.combinations(el, 2):
        if ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3) in sq:
            G.add_edge(x, y)
    return G


def kneser(n, k):
    V = [frozenset(c) for c in itertools.combinations(range(n), k)]
    return nx.Graph([(a, b) for a, b in itertools.combinations(V, 2) if not (a & b)])


def hamming(d, q):
    V = list(itertools.product(range(q), repeat=d))
    return nx.Graph([(x, y) for x, y in itertools.combinations(V, 2)
                     if sum(a != b for a, b in zip(x, y)) == 1])


def complete_multipartite(t, r):
    return nx.complete_multipartite_graph(*([r] * t))


def triangular(n):
    return nx.line_graph(nx.complete_graph(n))


EXAMPLES = [
    ("C5 = Paley(5)", nx.cycle_graph(5)),
    ("C6", nx.cycle_graph(6)),
    ("C8", nx.cycle_graph(8)),
    ("Q3 = H(3,2)", hamming(3, 2)),
    ("Q4 = H(4,2)", hamming(4, 2)),
    ("Paley(9) = rook 3x3 = H(2,3)", paley9()),
    ("H(3,3)", hamming(3, 3)),
    ("Paley(13)", paley(13)),
    ("Paley(17)", paley(17)),
    ("Petersen = K(5,2)", kneser(5, 2)),
    ("Kneser K(6,2)", kneser(6, 2)),
    ("Kneser K(7,2)", kneser(7, 2)),
    ("Kneser K(7,3)", kneser(7, 3)),
    ("K_{3x2} (octahedron)", complete_multipartite(3, 2)),
    ("K_{3x3}", complete_multipartite(3, 3)),
    ("T(6) = L(K6)", triangular(6)),
    ("3 K_4 (union of cliques)", nx.disjoint_union_all([nx.complete_graph(4)] * 3)),
]


def main():
    print("%-30s %4s %3s %8s %8s %5s %6s %s" % ("graph", "m", "k", "s", "Hoffman", "alpha",
                                               "beta", "alpha==H"))
    for name, G in EXAMPLES:
        A = nx.to_numpy_array(G)
        m = A.shape[0]
        degs = A.sum(axis=1)
        assert np.all(degs == degs[0]), name + " not regular"
        k = degs[0]
        ev = np.linalg.eigvalsh(A)
        s = ev[0]
        H = m * (-s) / (k - s)
        alpha = nx.graph_clique_number(nx.complement(G)) if hasattr(nx, "graph_clique_number") \
            else max(len(c) for c in nx.find_cliques(nx.complement(G)))
        # PSD check of I - A/s (smallest eigenvalue should be ~0)
        lam = np.linalg.eigvalsh(np.eye(m) - A / s)[0]
        print("%-30s %4d %3d %8.4f %8.4f %5d %6.3f %s  (min eig of I-A/s = %.1e)" % (
            name, m, k, s, H, alpha, 1 / abs(s), abs(alpha - H) < 1e-9, lam))


if __name__ == "__main__":
    main()
