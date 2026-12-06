"""Census of Shannon capacity for all graphs on <= 7 vertices (networkx graph atlas, 1253 graphs incl. the empty one).
For each graph: alpha(G); Lovasz theta(G) by SDP (Clarabel; max <J,X>, tr X = 1, X_ij = 0 on edges, X psd);
if alpha < theta - 1e-6, compute alpha(G x G) (strong product, exact max clique of the complement) and test
sqrt(alpha2) = theta.  Also the complement-free fractional bound alpha* (fractional vertex packing by clique cover,
LP over maximal cliques), which upper-bounds Theta and can beat theta only if ... (reported for undetermined graphs).
Output: counts of graphs with Theta settled by alpha = theta, by sqrt(alpha2) = theta, and the list of undetermined
graphs (graph6) with their bounds.  Numerical SDP (tolerance 1e-6): 'settled' means equality within 1e-6."""
import networkx as nx, numpy as np, cvxpy as cp
from networkx.algorithms.clique import max_weight_clique
from scipy.optimize import linprog
def alpha(G):
    if G.number_of_nodes() == 0: return 0
    return max_weight_clique(nx.complement(G), weight=None)[1]
def theta(G):
    n = G.number_of_nodes()
    if n == 0: return 0.0
    X = cp.Variable((n, n), symmetric=True)
    cons = [X >> 0, cp.trace(X) == 1] + [X[i, j] == 0 for i, j in G.edges()]
    p = cp.Problem(cp.Maximize(cp.sum(X)), cons); p.solve(solver=cp.CLARABEL)
    return p.value
def strong2(G):
    H = nx.strong_product(G, G); return nx.convert_node_labels_to_integers(H)
def frac_bound(G):
    # fractional clique-cover number of G = LP: min sum y_C, sum_{C ni v} y_C >= 1 (= alpha* >= Theta)
    cl = list(nx.find_cliques(G)); n = G.number_of_nodes()
    A = np.array([[1.0 if v in C else 0.0 for C in cl] for v in G.nodes()])
    r = linprog(np.ones(len(cl)), A_ub=-A, b_ub=-np.ones(n), bounds=(0, None), method='highs'); return r.fun
if __name__ == "__main__":
    stats = {'alpha=theta': 0, 'sqrt(alpha2)=theta': 0, 'undetermined': 0}
    und = []
    for G in nx.graph_atlas_g()[1:]:
        a, t = alpha(G), theta(G)
        if t - a < 1e-6: stats['alpha=theta'] += 1; continue
        a2 = alpha(strong2(G))
        if t - np.sqrt(a2) < 1e-6: stats['sqrt(alpha2)=theta'] += 1; continue
        stats['undetermined'] += 1
        und.append((G.number_of_nodes(), G.number_of_edges(), nx.to_graph6_bytes(G, header=False).decode().strip(), a, np.sqrt(a2), t, frac_bound(G)))
    print(f"graphs on 1..7 vertices: {sum(stats.values())};  {stats}")
    print("undetermined graphs: n, m, graph6, alpha, sqrt(alpha(G^2)), theta, fractional clique cover")
    for row in und: print("  ", row[0], row[1], row[2], row[3], f"{row[4]:.4f}", f"{row[5]:.6f}", f"{row[6]:.4f}")
