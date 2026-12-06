"""As x24_minrank_sat.py, with exact symmetry breaking: if rank M = r = |I| for an independent set I of G, then
M[I,I] = identity (diagonal 1, off-diagonal 0 since I is independent), so U_I, V_I are invertible r x r and the
GL_r action (U -> U g, V -> V g^{-T}) can put U_I = I_r, forcing V_I = I_r.  This loses no generality."""
import sys, time
import networkx as nx
from networkx.algorithms.clique import find_cliques
from pycryptosat import Solver
r = int(sys.argv[1])
g6 = sys.argv[2] if len(sys.argv) > 2 else "WsaCC@OIHHCSGWK?H@yGmOep@\\B???^AC]AEFPA_uOcAyCO"
G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes()
I = max(find_cliques(nx.complement(G)), key=len)
print(f"alpha(G) = {len(I)}, independent set {sorted(I)}")
assert len(I) == r, "symmetry breaking needs alpha == r"
s = Solver(threads=4); cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
U = [[new() for _ in range(r)] for _ in range(n)]; V = [[new() for _ in range(r)] for _ in range(n)]
for idx, v in enumerate(I):
    for k in range(r):
        s.add_clause([U[v][k] if k == idx else -U[v][k]]); s.add_clause([V[v][k] if k == idx else -V[v][k]])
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
print(f"n={n} r={r}: minrank_F2 <= {r} is {'SAT' if sat else 'UNSAT'}  ({time.time()-t:.1f}s)")
