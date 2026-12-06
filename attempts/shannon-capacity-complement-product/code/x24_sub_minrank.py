"""Exhaustive exact test: is minrank_F2(X24[W]) <= 7 for some induced subgraph on |W| in {20,...,23} vertices?
(Earlier attempt: such a W with |W| >= 20 would give Theta(X[W]) Theta(Xbar[W]) <= 7 * theta(Xbar[W]) < |W|.)
Since minrank >= alpha, only W with alpha(X24[W]) <= 7 matter; alpha(X24) = 7 so alpha(X24[W]) <= 7 always.
If alpha(W) = 7 use the exact GL_7 symmetry break (U_I = V_I = I); otherwise the plain encoding."""
import itertools, sys
from multiprocessing import Pool
import networkx as nx
from pycryptosat import Solver
X24 = "WsaCC@OIHHCSGWK?H@yGmOep@\\B???^AC]AEFPA_uOcAyCO"
G0 = nx.from_graph6_bytes(X24.encode()); r = 7
def test(W):
    G = G0.subgraph(W); W = list(W); n = len(W); idx = {v: i for i, v in enumerate(W)}
    I = max(nx.find_cliques(nx.complement(G)), key=len)
    s = Solver(); cnt = [0]
    def new():
        cnt[0] += 1; return cnt[0]
    U = [[new() for _ in range(r)] for _ in range(n)]; V = [[new() for _ in range(r)] for _ in range(n)]
    if len(I) == r:
        for t, v in enumerate(I):
            for k in range(r):
                s.add_clause([U[idx[v]][k] if k == t else -U[idx[v]][k]]); s.add_clause([V[idx[v]][k] if k == t else -V[idx[v]][k]])
    def con(i, j, tg):
        ps = []
        for k in range(r):
            p = new(); a, b = U[i][k], V[j][k]
            s.add_clause([-p, a]); s.add_clause([-p, b]); s.add_clause([p, -a, -b]); ps.append(p)
        s.add_xor_clause(ps, bool(tg))
    for a in W:
        con(idx[a], idx[a], 1)
        for b in W:
            if a != b and not G0.has_edge(a, b): con(idx[a], idx[b], 0)
    sat, _ = s.solve()
    return sat, len(I), tuple(W)
if __name__ == "__main__":
    for m in (23, 22, 21, 20):
        subs = [tuple(v for v in range(24) if v not in D) for D in itertools.combinations(range(24), 24 - m)]
        with Pool(8) as p: res = p.map(test, subs, chunksize=16)
        sats = [w for s_, a, w in res if s_]
        alphas = sorted(set(a for _, a, _ in res))
        print(f"|W|={m}: {len(subs)} subsets, alpha values {alphas}; minrank_F2 <= 7 for {len(sats)} of them"
              + (f"; e.g. {sats[0]}" if sats else ""), flush=True)
