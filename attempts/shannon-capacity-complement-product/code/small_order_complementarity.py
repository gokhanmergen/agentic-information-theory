"""Small-order check of Theta(G) Theta(co-G) >= n via independent sets of G, co-G and their strong squares.

For every graph G on n <= 7 vertices (networkx atlas, Read-Wilson; counts checked against OEIS A000088)
and every graph on 8 vertices (all one-vertex extensions of the 1044 seven-vertex graphs), find
independent sets I1 of G, J1 of co-G, I2 of G x G, J2 of co-G x co-G (strong products) such that
    max(|I1||J1|, sqrt(|I2||J2|), sqrt(|I2|)|J1|, |I1| sqrt(|J2|)) >= n.
Since Theta(H) >= alpha(H^k)^(1/k), each such certificate proves Theta(G)Theta(co-G) >= n.
Every certificate set is re-verified for independence explicitly (this is all the lower bound needs).
Graphs where the *maximum* independent sets (exact, networkx clique search) still fail are listed;
for them only the stated k<=2 certificates are exhausted, nothing more.
Run: python3 small_order_complementarity.py   (about 15 s)
"""
import itertools, math
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

def max_indep(G):
    return max(nx.find_cliques(nx.complement(G)), key=len)

def is_indep(G, S):
    return all(not G.has_edge(u, v) for u, v in itertools.combinations(S, 2))

def strong_sq(G):
    return nx.strong_product(G, G)

def certify(G):
    n = G.number_of_nodes(); Gc = nx.complement(G)
    I1, J1 = max_indep(G), max_indep(Gc)
    assert is_indep(G, I1) and is_indep(Gc, J1)
    if len(I1) * len(J1) >= n:
        return True, (len(I1), len(J1), None, None)
    G2, Gc2 = strong_sq(G), strong_sq(Gc)
    I2, J2 = max_indep(G2), max_indep(Gc2)
    assert is_indep(G2, I2) and is_indep(Gc2, J2)
    a, b, a2, b2 = len(I1), len(J1), len(I2), len(J2)
    ok = max(a * b, math.sqrt(a2 * b2), math.sqrt(a2) * b, a * math.sqrt(b2)) >= n - 1e-12
    return ok, (a, b, a2, b2)

counts = {}
fails = []
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n == 0: continue
    counts[n] = counts.get(n, 0) + 1
    ok, data = certify(G)
    if not ok: fails.append((n, sorted(G.edges()), data))
assert [counts[n] for n in range(1, 8)] == [1, 2, 4, 11, 34, 156, 1044], counts
print("graphs per order 1..7:", [counts[n] for n in range(1, 8)])
for f in fails: print("UNCERTIFIED", f)
# the two n=7 failures must be C7 and its complement
C7 = nx.cycle_graph(7)
assert len(fails) == 2 and all(nx.is_isomorphic(nx.Graph(e), C7) or nx.is_isomorphic(nx.Graph(e), nx.complement(C7)) for _, e, _ in fails)

# order 8: all one-vertex extensions (every 8-vertex graph arises this way)
seen, fails8, ext = {}, [], 0
for G in graph_atlas_g():
    if G.number_of_nodes() != 7: continue
    for mask in range(128):
        H = G.copy(); H.add_node(7); ext += 1
        H.add_edges_from((i, 7) for i in range(7) if mask >> i & 1)
        ok, data = certify(H)
        if ok: continue
        h = nx.weisfeiler_lehman_graph_hash(H)
        if any(nx.is_isomorphic(K, H) for K in seen.get(h, [])): continue
        seen.setdefault(h, []).append(H)
        fails8.append((sorted(H.edges()), data))
print("order-8 extensions checked:", ext)
W8 = nx.circulant_graph(8, [1, 4])
for e, data in fails8:
    H = nx.Graph(e)
    print("UNCERTIFIED n=8", e, data, "triangle-free" if not any(len(c) >= 3 for c in nx.find_cliques(H)) else "co-triangle-free",
          "Wagner" if nx.is_isomorphic(H, W8) or nx.is_isomorphic(H, nx.complement(W8)) else "")
print("orders <= 6: all certified; order 7: only C7, co-C7 uncertified; order 8:", len(fails8), "uncertified graphs")
