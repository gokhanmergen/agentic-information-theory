"""Brute-force check of 2026-12-05-codex-scheduled.md: for the binary cycle code C(G) of a finite graph G and a nonbridge
edge e, the coordinate norm satisfies  N^(e) = R(G) + R(G_e)  (G_e = G with e subdivided once) and N^(e) <= 2R + 1.
Random connected multigraph-free graphs with m <= 14 edges (n in 3..9), 2000 trials; codes and all distances by exhaustive enumeration
(numpy popcount over all 2^m words).  seed 3."""
import itertools, random, numpy as np, networkx as nx
random.seed(3)
def cycle_code(G):
    E = list(G.edges()); m = len(E); idx = {e: i for i, e in enumerate(E)}
    T = nx.minimum_spanning_tree(G); basis = []
    for (u, v) in E:
        if T.has_edge(u, v): continue
        path = nx.shortest_path(T, u, v); vec = 1 << idx[(u, v)]
        for a, b in zip(path, path[1:]):
            vec ^= 1 << (idx[(a, b)] if (a, b) in idx else idx[(b, a)])
        basis.append(vec)
    code = [0]
    for b in basis: code += [c ^ b for c in code]
    return E, m, np.array(code, dtype=np.int64)
pc = np.bitwise_count
def dist_to(words, code):
    if len(code) == 0: return np.full(len(words), 10**9)
    return np.min(pc(words[:, None] ^ code[None, :]), axis=1)
def covering_radius(G):
    E, m, code = cycle_code(G); words = np.arange(1 << m, dtype=np.int64)
    return int(dist_to(words, code).max())
checked = bad = notacc = 0
for trial in range(2000):
    n = random.randint(3, 9); m = random.randint(n, min(14, n*(n-1)//2))
    G = nx.gnm_random_graph(n, m, seed=random.randint(0, 10**9))
    if not nx.is_connected(G) or G.number_of_edges() > 14: continue
    E, m, code = cycle_code(G)
    if len(code) == 1: continue
    words = np.arange(1 << m, dtype=np.int64); R = int(dist_to(words, code).max())
    bridges = set(nx.bridges(G)) | {(v, u) for u, v in nx.bridges(G)}
    for i, (u, v) in enumerate(E):
        if (u, v) in bridges: continue
        C0 = code[((code >> i) & 1) == 0]; C1 = code[((code >> i) & 1) == 1]
        N = int((dist_to(words, C0) + dist_to(words, C1)).max())
        H = G.copy(); H.remove_edge(u, v); w = ('s', u, v); H.add_edge(u, w); H.add_edge(w, v)
        if H.number_of_edges() > 15: continue
        Re = covering_radius(H); checked += 1
        if N != R + Re: bad += 1; print("MISMATCH", nx.to_graph6_bytes(G), (u, v), N, R, Re)
        if N > 2*R + 1: notacc += 1
print(f"checked {checked} (graph, nonbridge edge) pairs: formula mismatches = {bad}, unacceptable coordinates = {notacc}")
