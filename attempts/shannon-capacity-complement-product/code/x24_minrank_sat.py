"""Exact decision of minrank_F2(X24) <= r by SAT (CryptoMiniSat, native XOR).
Haemers fitting matrix for Theta(G): M_ii = 1, M_ij = 0 whenever i != j are NON-adjacent in G (entries on edges free);
then Theta(G) <= rank(M).  minrank <= r  iff  exists U, V in F2^{n x r} with <u_i,v_i> = 1 and <u_i,v_j> = 0 on
ordered non-adjacent pairs.  Encoding: AND variables p_ijk = u_ik & v_jk (Tseitin), XOR_k p_ijk = target.
Usage: python x24_minrank_sat.py r [graph6]   (default X24 = Holt-Royle alltrans24_k=07 #54)."""
import sys, time, itertools
import networkx as nx
from pycryptosat import Solver
r = int(sys.argv[1])
g6 = sys.argv[2] if len(sys.argv) > 2 else "WsaCC@OIHHCSGWK?H@yGmOep@\\B???^AC]AEFPA_uOcAyCO"
G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes()
s = Solver(threads=4)
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
U = [[new() for _ in range(r)] for _ in range(n)]
V = [[new() for _ in range(r)] for _ in range(n)]
def constrain(i, j, target):
    ps = []
    for k in range(r):
        p = new(); a, b = U[i][k], V[j][k]
        s.add_clause([-p, a]); s.add_clause([-p, b]); s.add_clause([p, -a, -b]); ps.append(p)
    s.add_xor_clause(ps, bool(target))
for i in range(n):
    constrain(i, i, 1)
    for j in range(n):
        if i != j and not G.has_edge(i, j): constrain(i, j, 0)
t = time.time(); sat, sol = s.solve()
print(f"n={n} r={r}: minrank_F2 <= {r} is {'SAT' if sat else 'UNSAT'}  ({time.time()-t:.1f}s, {cnt[0]} vars)")
if sat:
    import numpy as np
    Um = np.array([[int(sol[U[i][k]]) for k in range(r)] for i in range(n)]); Vm = np.array([[int(sol[V[i][k]]) for k in range(r)] for i in range(n)])
    M = (Um @ Vm.T) % 2
    ok = all(M[i, i] == 1 for i in range(n)) and all(M[i, j] == 0 for i in range(n) for j in range(n) if i != j and not G.has_edge(i, j))
    print("  witness verified:", ok)
