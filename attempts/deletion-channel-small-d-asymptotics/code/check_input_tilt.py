"""Check Claim 1 of 2026-12-02-codex-cat-sync.md at small block lengths:
  P_n'(0)(x) = 2^{-n} ln2 (a_n(x) - mean_U a_n),  a_n(x) = sum over runs of l log2 l,
  R_n'(0) = -1 + mean_U a_n / n.
Exact n-bit deletion channel: P(y|x) = N(y in x) d^{n-|y|} (1-d)^{|y|}, N = number of subsequence embeddings.
Capacity-achieving input P_n(d) by Blahut-Arimoto (run to convergence, float64); derivative estimated by the
Richardson combination 2 D(d) - D(2d) with D(d) = (P(d) - U)/d, which removes the O(d) term."""
import itertools, numpy as np
from math import log2, log
def runs(x):
    r, c = [], 1
    for i in range(1, len(x)):
        if x[i] == x[i-1]: c += 1
        else: r.append(c); c = 1
    r.append(c); return r
def emb(y, x):
    m = len(y); D = [1] + [0]*m
    for c in x:
        for j in range(m, 0, -1):
            if y[j-1] == c: D[j] += D[j-1]
    return D[m]
def channel(n, d):
    X = list(itertools.product((0, 1), repeat=n))
    Y = [y for k in range(n+1) for y in itertools.product((0, 1), repeat=k)]
    W = np.array([[emb(y, x)*d**(n-len(y))*(1-d)**len(y) for y in Y] for x in X])
    return X, W
def ba(W, iters=200000, tol=1e-16):
    p = np.full(W.shape[0], 1/W.shape[0]); lW = np.where(W > 0, np.log(np.where(W > 0, W, 1)), 0)
    for _ in range(iters):
        q = p @ W; lq = np.log(np.where(q > 0, q, 1))
        D = np.sum(W*(lW - lq), axis=1)
        pn = p*np.exp(D); pn /= pn.sum()
        if np.max(np.abs(pn - p)) < tol: p = pn; break
        p = pn
    q = p @ W; lq = np.log(np.where(q > 0, q, 1))
    return p, float(p @ np.sum(W*(lW - lq), axis=1))/log(2)
for n in range(3, 9):
    X, _ = channel(n, 0.0)
    a = np.array([sum(l*log2(l) for l in runs(x)) for x in X]); abar = a.mean()
    pred = 2.0**-n*log(2)*(a - abar)
    est = []
    for d in (1e-3, 2e-3):
        _, W = channel(n, d); p, _ = ba(W); est.append((p - 2.0**-n)/d)
    rich = 2*est[0] - est[1]
    rel = np.max(np.abs(rich - pred))/np.max(np.abs(pred))
    print(f"n={n}: R_n'(0) = -1 + abar/n = {-1 + abar/n:+.6f};  max|P'_est - P'_pred| / max|P'_pred| = {rel:.2e}", flush=True)
