r"""Exact optimal uniquely decodable (zero-error) code pairs for the 2-user binary adder channel y = x1 + x2 (in Z),
which by Claim 1 of 2026-12-02-claude-opus-5-5-linear-switching-mac.md is the frozen maximal-error problem for the BAC.
For each n and each C1 (up to translation/coordinate symmetry handled crudely: 0 in C1 is WLOG? no -- BAC is not
translation invariant, so we enumerate all C1), the largest C2 is a maximum independent set in the graph on {0,1}^n
joining c2 ~ c2' when c2 - c2' in (C1 - C1) \ {0}.  Outputs the Pareto frontier of (|C1|, |C2|) for n <= 4 and the
best finite-length lower bounds on the sum rate and the (2,1),(1,1) rays.  (Products of UD pairs are UD, so each
frontier point gives a valid asymptotic inner point ((log2|C1|)/n, (log2|C2|)/n).)"""
import itertools, sys, math
import networkx as nx
def frontier(n):
    V = list(itertools.product((0, 1), repeat=n))
    best = {}
    for mask in range(1, 1 << len(V)):
        C1 = [V[i] for i in range(len(V)) if mask >> i & 1]
        if C1[0] != V[0] and len(C1) > 1 and False: pass
        D = {tuple(a - b for a, b in zip(u, w)) for u in C1 for w in C1 if u != w}
        G = nx.Graph(); G.add_nodes_from(range(len(V)))
        for i, j in itertools.combinations(range(len(V)), 2):
            if tuple(a - b for a, b in zip(V[i], V[j])) in D: G.add_edge(i, j)
        m = max(len(c) for c in nx.find_cliques(nx.complement(G)))
        k = len(C1)
        if best.get(k, 0) < m: best[k] = m
    pareto = sorted((k, m) for k, m in best.items() if not any(k2 >= k and m2 >= m and (k2, m2) != (k, m) for k2, m2 in best.items()))
    return pareto
for n in range(1, int(sys.argv[1]) + 1):
    P = frontier(n)
    s = max(math.log2(k*m)/n for k, m in P)
    print(f"n={n}: Pareto (|C1|,|C2|) = {P};  best sum rate {s:.5f}")
