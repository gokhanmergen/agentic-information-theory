import numpy as np, networkx as nx, cvxpy as cp, itertools, sys
from networkx.generators.atlas import graph_atlas_g

def rank_mod(M, p):
    M = (np.array(M, dtype=np.int64) % p).copy()
    r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % p: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p-2, p)
        M[r] = (M[r]*inv) % p
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c]*M[r]) % p
        r += 1
        if r == rows: break
    return r

def theta(Adj):
    n = Adj.shape[0]
    B = cp.Variable((n, n), symmetric=True)
    cons = [B >> 0, cp.trace(B) == 1]
    for i in range(n):
        for j in range(i+1, n):
            if Adj[i, j]: cons.append(B[i, j] == 0)
    pr = cp.Problem(cp.Maximize(cp.sum(B)), cons)
    pr.solve(solver='CLARABEL')
    return pr.value

def build(AH, m):
    K = AH.shape[0]
    I = np.eye(m, dtype=int); J = np.ones((m, m), dtype=int)
    # G: (g,i)~(h,j), g!=h: H-edge -> i!=j ; non-H -> i==j
    A = np.kron(AH, J - I) + np.kron(1 - AH - np.eye(K, dtype=int), I)
    MG = np.kron(np.ones((K, K), dtype=int), I) - np.kron(AH, J)
    return A, MG

if __name__ == '__main__':
    Kmax = int(sys.argv[1]); ms = [int(x) for x in sys.argv[2].split(',')]
    res = []
    for H in graph_atlas_g()[1:]:
        K = H.number_of_nodes()
        if K < 2 or K > Kmax: continue
        AH = nx.to_numpy_array(H, dtype=int)
        for m in ms:
            A, MG = build(AH, m)
            n = K*m
            # check fitting
            assert all((MG[i, j] == 0) for i in range(n) for j in range(n) if i != j and not A[i, j])
            rk = {p: rank_mod(MG, p) for p in (2, 3, 5, 7)}
            best = min(rk.values())
            Ab = 1 - A - np.eye(n, dtype=int)
            th = theta(Ab)
            ratio = best*th/n
            res.append((ratio, K, m, sorted(H.edges()), rk, th))
            if ratio < 1: print(f"HIT ratio={ratio:.4f} n={n} K={K} m={m} H={sorted(H.edges())} rk={rk} thetaGbar={th:.4f}", flush=True)
    res.sort(key=lambda t: t[0])
    for r in res[:15]: print(r)
