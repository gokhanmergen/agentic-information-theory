"""Numerical test of Claim 1 of 2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md.
I_fc(X;Y) = E_Y[ D_KL(P_{X|Y}||u) + c D_chi2(P_{X|Y}||u) ],  D_chi2(P||u) = (q sum P^2 - 1)/2,  X ~ uniform on [q].
(b) S_q-symmetric channels (Potts M_lambda: y = x w.p. lambda-part, i.e. rows (1-lambda)u + lambda e_x, lambda in
    [-1/(q-1), 1]; and 'subset reveal' channels: a uniformly random k-subset S is revealed together with 1[x in S],
    flipped with probability eps): subadditivity deficit I(Y1)+I(Y2)-I(Y1,Y2) for random pairs, at c = c_an(q),
    and at multiples of c_an to see where it fails.
(a) Non-symmetric random channels: search for a violation at small c > 0 (KL alone is always subadditive)."""
import itertools, numpy as np
rng = np.random.default_rng(5)
def c_an(q):
    a = (q*np.log(q) - q + 1)/(q-1)**2; return 8*a/((q-1)*(q+5))
def Ifc(W, c):           # W: q x |Y| channel matrix (rows x), X uniform
    q = W.shape[0]; PY = W.mean(0); m = PY > 0
    post = (W[:, m]/q)/PY[m]          # q x |Y|, columns are P_{X|Y=y}
    kl = np.sum(np.where(post > 0, post*np.log(q*np.where(post > 0, post, 1)), 0), 0)
    chi = (q*np.sum(post**2, 0) - 1)/2
    return float(np.sum(PY[m]*(kl + c*chi)))
def joint(W1, W2):
    return np.einsum('xa,xb->xab', W1, W2).reshape(W1.shape[0], -1)
def potts(q, lam): return (1-lam)*np.ones((q, q))/q + lam*np.eye(q)
def subset_reveal(q, k, eps):
    subs = list(itertools.combinations(range(q), k)); cols = []
    for S in subs:
        for bit in (0, 1):
            cols.append([(1/len(subs))*((1-eps) if (x in S) == bit else eps) for x in range(q)])
    return np.array(cols).T
def sym_channel(q):
    if rng.random() < 0.5: return potts(q, rng.uniform(-1/(q-1), 1))
    k = int(rng.integers(1, q)); return subset_reveal(q, k, rng.uniform(0, 0.5))
if __name__ == "__main__":
    print("(b) S_q-symmetric pairs: min deficit I(Y1)+I(Y2)-I(Y1,Y2) over 3000 random pairs")
    for q in (3, 4, 5):
        ca = c_an(q)
        for mult in (1, 3, 10, 30):
            c = mult*ca; worst = np.inf
            for _ in range(3000):
                W1, W2 = sym_channel(q), sym_channel(q)
                worst = min(worst, Ifc(W1, c) + Ifc(W2, c) - Ifc(joint(W1, W2), c))
            print(f"  q={q} c={mult:>2}*c_an={c:.5f}: min deficit {worst:+.3e} {'(violation!)' if worst < -1e-12 else ''}", flush=True)
    print("(a) non-symmetric random channels (3 outputs each), random search for a violation")
    for q in (3, 4):
        for c in (0.0, 0.01, 0.1, 1.0):
            worst = np.inf
            for _ in range(20000):
                # near-deterministic random channels make chi2 superadditivity visible
                W1 = rng.dirichlet(np.full(3, 0.3), q); W2 = rng.dirichlet(np.full(3, 0.3), q)
                worst = min(worst, Ifc(W1, c) + Ifc(W2, c) - Ifc(joint(W1, W2), c))
            print(f"  q={q} c={c}: min deficit {worst:+.3e} {'(violation)' if worst < -1e-12 else ''}", flush=True)
