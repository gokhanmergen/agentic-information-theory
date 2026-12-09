import itertools, numpy as np, networkx as nx, sys
def minrank_le(G, r, p, I=None):
    """Decide whether some fitting matrix of G over F_p has rank <= r (exact backtracking).
    Fitting: M_xx != 0, M_xy = 0 for distinct non-adjacent x,y.  M = U V^T, rows u_x, v_x in F_p^r."""
    n = G.number_of_nodes(); nodes = list(range(n))
    adj = nx.to_numpy_array(G, nodelist=nodes).astype(int)
    vecs = np.array(list(itertools.product(range(p), repeat=r)), dtype=np.int64)  # p^r x r
    D = (vecs @ vecs.T) % p   # D[a,b] = <vec_a, vec_b>
    order = []
    if I is not None:
        order = list(I)
    order += [x for x in nodes if x not in order]
    # pairs (a,b) with <a,b> != 0
    pairs = np.argwhere(D != 0)
    assign = {}
    sys.setrecursionlimit(10000)
    def rec(k):
        if k == n: return True
        x = order[k]
        cand = pairs
        if I is not None and k < len(I):
            # WLOG u = v = e_k (GL_r normalization on the independent set)
            e = [0]*r; e[k] = 1
            idx = int(sum(e[j]*p**(r-1-j) for j in range(r)))
            cand = np.array([[idx, idx]])
        for y,(a,b) in assign.items():
            if not adj[x,y]:
                m = (D[cand[:,0], b] == 0) & (D[a, cand[:,1]] == 0)
                cand = cand[m]
                if len(cand)==0: return False
        for a,b in cand:
            assign[x] = (a,b)
            if rec(k+1): return True
            del assign[x]
        return False
    return rec(0)
if __name__ == '__main__':
    E = eval(sys.argv[1]); r = int(sys.argv[2])
    G = nx.Graph(E); G.add_nodes_from(range(8))
    Gc = nx.complement(G)
    for p in (2,3,5,7):
        for name,H in (("G",G),("Gc",Gc)):
            rr = r if name=="G" else r-1
            # independent set of size rr for symmetry breaking if exists
            C = nx.complement(H); I=None
            for c in nx.find_cliques(C):
                if len(c) >= rr: I = c[:rr]; break
            print(p, name, "rank<=%d?"%rr, minrank_le(H, rr, p, I), flush=True)
