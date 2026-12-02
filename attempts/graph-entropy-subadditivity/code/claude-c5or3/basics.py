"""Basic facts about G = C5^{v3} (OR / co-normal / disjunctive cube of C5).

Conventions (used in every script in this directory):
  * C5 lives on Z_5 with edges {i, i+-1}.
  * G = C5 v C5 v C5 on Z_5^3: x ~_G x'  iff  some coordinate differs by +-1.
    Distinct x, x' are NON-adjacent in G iff  x - x' in {0,+-2}^3 \\ {0} =: D (26 elements).
    Hence the complement of G is the Cayley graph Cay(Z_5^3, D) ~= C5bar^{strong 3} ~= C5^{strong 3}.
  * G (x) G (strong square) on Z_5^6: distinct u, v are NON-adjacent iff one half of u - v lies in D.

Checks performed (exact, combinatorial):
  1. |V(G)| = 125, G is 98-regular, complement 26-regular.
  2. alpha(G) = 8 (exhaustive clique search in the complement); omega(G) = 10 is in cliques_G.cpp.
  3. |Aut(G)| = 6000 = |D5 wr S3|: the stabiliser of vertex 0 in Aut(complement) has order 48,
     counted by a complete backtracking enumeration (networkx VF2 on the 26-regular complement).
  4. G is R-thin (no two vertices with equal closed neighbourhoods) and connected; this is the
     hypothesis of Imrich's theorem used for Aut(G (x) G) = Aut(G) wr S2 (order 7.2e7).
Run:  python basics.py      (VF2 enumeration of 6000 automorphisms: a few minutes)
"""
import itertools
import networkx as nx
from networkx.algorithms import isomorphism

Z5_3 = list(itertools.product(range(5), repeat=3))
IDX = {v: i for i, v in enumerate(Z5_3)}
D = [d for d in itertools.product((0, 2, 3), repeat=3) if d != (0, 0, 0)]  # {0,+-2}^3 \ 0
assert len(D) == 26


def sub(a, b):
    return tuple((x - y) % 5 for x, y in zip(a, b))


def G_adj(a, b):
    return a != b and any((x - y) % 5 in (1, 4) for x, y in zip(a, b))


def build():
    Gc = nx.Graph()  # complement of G
    Gc.add_nodes_from(Z5_3)
    Dset = set(D)
    for a, b in itertools.combinations(Z5_3, 2):
        if sub(a, b) in Dset:
            Gc.add_edge(a, b)
    G = nx.complement(Gc)
    return G, Gc


def main():
    G, Gc = build()
    degs = {d for _, d in G.degree()}
    degsc = {d for _, d in Gc.degree()}
    print("n =", G.number_of_nodes(), " deg(G) =", degs, " deg(complement) =", degsc)
    a = max(len(c) for c in nx.find_cliques(Gc))   # Gc is 26-regular: fast
    print("alpha(G) =", a, "  (omega(G) = 10 is computed by cliques_G.cpp)")
    # count all automorphisms of the complement (= Aut(G)) by complete VF2 enumeration
    total = 0
    stab = 0
    for m in isomorphism.GraphMatcher(Gc, Gc).isomorphisms_iter():
        total += 1
        stab += m[(0, 0, 0)] == (0, 0, 0)
    print("|Aut(G)| =", total, " |Stab(0)| =", stab, " (expected 6000 = 10^3 * 3!, 48)")
    # R-thinness
    closed = {}
    for v in G.nodes:
        key = frozenset(G[v]) | {v}
        closed.setdefault(key, []).append(v)
    print("R-thin:", all(len(c) == 1 for c in closed.values()), " connected:", nx.is_connected(G))
    print("|Aut(G) wr S2| =", 2 * total ** 2)


if __name__ == "__main__":
    main()
