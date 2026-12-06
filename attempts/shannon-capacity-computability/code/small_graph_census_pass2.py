"""Pass 2 of the small-graph Shannon capacity census (see small_graph_census.py, pass 1 log small_graph_census_pass1.log).
Recursive lower bound LB(G) on Theta(G), using only standard facts:
  LB >= alpha(G), sqrt(alpha(G x G));
  induced-subgraph monotonicity: LB(G) >= LB(G - v);
  disjoint union: Theta(G1 u G2) >= Theta(G1) + Theta(G2), so LB(G) >= sum of LB(components);
  join: Theta(G1 v G2) = max Theta(Gi), so LB(G) >= max LB(parts) (complement disconnected).
Upper bound UB(G) = theta(G) (Lovasz), and for a join, max of the parts' UB (theta is also max on joins).
Theta is settled when LB >= UB - 1e-6.  Memoised over isomorphism classes (WL hash + exact isomorphism test)."""
import networkx as nx, numpy as np
from small_graph_census import alpha, theta, strong2
memo = {}
def key(G):
    h = nx.weisfeiler_lehman_graph_hash(G) + f"|{G.number_of_nodes()}|{G.number_of_edges()}"
    for H, val in memo.get(h, []):
        if nx.is_isomorphic(G, H): return h, val
    return h, None
def bounds(G):
    G = nx.convert_node_labels_to_integers(G); n = G.number_of_nodes()
    if n == 0: return (0.0, 0.0)
    h, v = key(G)
    if v is not None: return v
    a = alpha(G); t = theta(G); lb = float(a); ub = t
    if ub - lb > 1e-6: lb = max(lb, np.sqrt(alpha(strong2(G))))
    comps = list(nx.connected_components(G))
    if len(comps) > 1:
        parts = [bounds(G.subgraph(c)) for c in comps]
        lb = max(lb, sum(p[0] for p in parts))
    else:
        cc = list(nx.connected_components(nx.complement(G)))
        if len(cc) > 1:
            parts = [bounds(G.subgraph(c)) for c in cc]
            lb = max(lb, max(p[0] for p in parts)); ub = min(ub, max(p[1] for p in parts))
    if ub - lb > 1e-6:
        for u in list(G.nodes()):
            lb = max(lb, bounds(G.subgraph([w for w in G.nodes() if w != u]))[0])
    memo.setdefault(h, []).append((G, (lb, ub)))
    return (lb, ub)
if __name__ == "__main__":
    und = []; total = 0
    for G in nx.graph_atlas_g()[1:]:
        total += 1; lb, ub = bounds(G)
        if ub - lb > 1e-6:
            und.append((G.number_of_nodes(), G.number_of_edges(), nx.to_graph6_bytes(G, header=False).decode().strip(), lb, ub,
                        sorted(d for _, d in G.degree())))
    print(f"graphs on 1..7 vertices: {total}; Theta settled by the standard bounds: {total - len(und)}; undetermined: {len(und)}")
    for r in und: print(f"   n={r[0]} m={r[1]} {r[2]}: {r[3]:.6f} <= Theta <= {r[4]:.6f}  degrees {r[5]}")
