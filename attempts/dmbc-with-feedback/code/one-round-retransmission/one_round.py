"""Heuristic (non-certified) search over single-letter one-round retransmission updates S.

Two phases: phase 1 carries a uniform bit X for user 1, phase 2 a uniform bit X' for user 2
(index-aligned).  The update S is an arbitrary deterministic function of
(X, X', N1, N2, N1', N2'), where N are the four independent per-letter noise/erasure bits.
Receiver i knows K_i (its own two outputs).  The figure of merit is
    F = F1 + F2,  F1 = H(S|K1) - 2 H(S|K1,X),  F2 = H(S|K2) - 2 H(S|K2,X'),
and (Details, Claim 4) the scheme beats TDMA iff F > 0.  S = const gives F = 0.

Channels:  bsc p        Y_i = X xor N_i, N_i ~ Bern(p) independent
           bec e        Y_i = X or erasure (N_i = 1 w.p. e), receivers see only their own output
           becinf e     as bec, but receiver i also sees the other receiver's erasure flag
Usage: python3 one_round.py CHANNEL PARAM K RESTARTS [SEED]
Prints the best F found by first-improvement hill climbing over all K^64 tables.
"""
import itertools, sys
import numpy as np

def setup(ch, q):
    cfg = np.array(list(itertools.product([0, 1], repeat=6)))  # X, X', N1, N2, N1', N2'
    X, Xp, N1, N2, N1p, N2p = cfg.T
    pr = 0.25 * np.prod(np.where(cfg[:, 2:] == 1, q, 1 - q), axis=1)
    if ch == "bsc":
        K1 = (X ^ N1, Xp ^ N1p); K2 = (X ^ N2, Xp ^ N2p)
    else:
        er = lambda x, n: np.where(n == 1, 2, x)
        K1 = (er(X, N1), er(Xp, N1p)); K2 = (er(X, N2), er(Xp, N2p))
        if ch == "becinf":
            K1 = K1 + (N2, N2p); K2 = K2 + (N1, N1p)
    def gm(keys):
        lab = np.zeros(64, int)
        for v in keys: lab = lab * 8 + v
        _, inv = np.unique(lab, return_inverse=True)
        M = np.zeros((inv.max() + 1, 64)); M[inv, np.arange(64)] = 1
        return M
    terms = [(gm(K1), 1.0), (gm(K1 + (X,)), -2.0), (gm(K2), 1.0), (gm(K2 + (Xp,)), -2.0)]
    return pr, terms

def F(f, pr, terms, k):
    Q = np.zeros((64, k)); Q[np.arange(64), f] = 1
    J = pr[:, None] * Q; v = 0.0
    for M, c in terms:
        A = M @ J; g = A.sum(1, keepdims=True)
        m = A > 0
        v += c * (-(A[m] * np.log2((A / np.maximum(g, 1e-300))[m])).sum())
    return v

if __name__ == "__main__":
    ch, q, k, R = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    pr, terms = setup(ch, q)
    rng = np.random.default_rng(seed); best = -np.inf
    for r in range(R):
        f = rng.integers(0, k, 64); v = F(f, pr, terms, k); improved = True
        while improved:
            improved = False
            for i in rng.permutation(64):
                for s in range(k):
                    if s == f[i]: continue
                    g = f.copy(); g[i] = s; w = F(g, pr, terms, k)
                    if w > v + 1e-12: f, v, improved = g, w, True
        if v > best: best, bf = v, f.copy()
    print(f"{ch} param={q} K={k} restarts={R} seed={seed}  best F = {best:.6f}")
