"""Crown reduction census for Shannon capacity on small graphs.

Exact combinatorics only (no SDP). For every graph G on n <= 7 vertices (networkx atlas,
up to isomorphism) we
  * compute tau(G) = n - alpha(G);
  * test crown-freeness: G is crown-free iff every nonempty independent set J has
    |N(J)| > |J| (Hall-surplus characterisation, see the attempt file);
  * for the eight 7-vertex graphs left undetermined by the 2026-12-06 census, report
    whether a crown exists (a crown would reduce Theta to a <=6-vertex graph).
Then it checks the kernel theorem constructively: every graph with tau(G) <= t reduces by
repeated crown removal to a crown-free core on at most 2*tau-1 vertices (or the empty graph).
Run: python3 crown_kernel_census.py
"""
from itertools import combinations
import networkx as nx

UNDETERMINED = ["FhCKG", "Fh_gg", "FhEK_", "FlO[O", "FlgGg", "FhcYG", "FhUk_", "FzM]W"]


def indep_sets(G):
    nodes = list(G.nodes())
    for r in range(1, len(nodes) + 1):
        for J in combinations(nodes, r):
            if all(not G.has_edge(a, b) for a, b in combinations(J, 2)):
                yield set(J)


def find_crown(G):
    """Return (C, H, matching) for a crown, or None. Uses the surplus argument:
    take a nonempty independent J with |N(J)|-|J| minimal (<=0), then shrink to a
    minimal such set; Hall then gives a matching of N(J) into J."""
    best = None
    for J in indep_sets(G):
        N = set().union(*(set(G[v]) for v in J)) - J
        s = len(N) - len(J)
        if s <= 0 and (best is None or (s, len(J)) < (best[0], len(best[1]))):
            best = (s, J, N)
    if best is None:
        return None
    _, C, H = best
    B = nx.Graph()
    B.add_nodes_from(("h", h) for h in H)
    B.add_nodes_from(("c", c) for c in C)
    B.add_edges_from((("h", h), ("c", c)) for h in H for c in C if G.has_edge(h, c))
    M = nx.bipartite.maximum_matching(B, top_nodes=[("h", h) for h in H])
    m = {h: M[("h", h)][1] for h in H if ("h", h) in M}
    assert len(m) == len(H), "Hall failed: argument in attempt file would be wrong"
    return C, H, m


def alpha(G):
    return max((len(J) for J in indep_sets(G)), default=0)


def reduce_core(G):
    """Repeatedly remove crowns; return (core, r) with G == core + K_r-bar cohomomorphically."""
    G = G.copy()
    r = 0
    while G.number_of_nodes() > 0:
        cr = find_crown(G)
        if cr is None:
            break
        C, H, _ = cr
        r += len(C)
        G.remove_nodes_from(C | H)
    return G, r


def main():
    print("== crown test on the 8 undetermined 7-vertex graphs ==")
    for g6 in UNDETERMINED:
        G = nx.from_graph6_bytes(g6.encode())
        cr = find_crown(G)
        print(g6, "m=%d alpha=%d tau=%d" % (G.number_of_edges(), alpha(G), 7 - alpha(G)),
              "crown-free" if cr is None else "CROWN %s" % (cr,))
    print("== kernel check over the atlas (n<=7) ==")
    bad = 0
    for G in nx.graph_atlas_g()[1:]:
        n = G.number_of_nodes()
        a = alpha(G)
        tau = n - a
        core, r = reduce_core(G)
        k = core.number_of_nodes()
        if k > 0:
            ok = k <= 2 * tau - 1 and alpha(core) < k - alpha(core) and r + alpha(core) == a
        else:
            ok = r == a
        bad += not ok
    print("graphs checked:", len(nx.graph_atlas_g()) - 1, "violations:", bad)
    # crown-free graphs with tau <= 4 on <= 7 vertices
    print("== crown-free graphs with tau <= 4 (all have <= 7 vertices) ==")
    cnt = {}
    for G in nx.graph_atlas_g()[1:]:
        n = G.number_of_nodes(); a = alpha(G); tau = n - a
        if tau <= 4 and find_crown(G) is None:
            cnt[(n, tau)] = cnt.get((n, tau), 0) + 1
    print("counts (n,tau)->#:", dict(sorted(cnt.items())))


if __name__ == "__main__":
    main()
