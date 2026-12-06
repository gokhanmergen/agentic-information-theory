"""Local-search counterexample hunt for the q-ary Courtade-Kumar conjecture at sizes outside the certified cases:
(q, n) in {(3,5), (3,6), (4,4), (5,4)}.  Objective: I(f(X); Y) - [log2 q - h(a) - a log2(q-1)] (bits), X uniform,
Y = QSC(q, a)^n output.  Since X is uniform and the channel symmetric, P(f = k | y) = sum_x K(y, x) 1{f(x) = k} with
K(y, x) = (1-a)^{n-d} (a/(q-1))^d, d = Hamming distance; a single-point relabel changes two posterior columns by
+-K[:, x], so each move is O(N q).  Moves: best-improvement over all (x, new label) per sweep, from random starts
(random functions, random balanced functions, 'plurality' and 'sum mod q' seeds), plus random kicks.
Reports the best gap found (negative = dictator better).  seed 0."""
import itertools, math, sys, numpy as np
rng = np.random.default_rng(0)
def H(P):  # rowwise entropy, bits
    P = np.clip(P, 1e-300, 1); return -(P*np.log2(P)).sum(axis=-1)
def setup(q, n, a):
    X = np.array(list(itertools.product(range(q), repeat=n)))
    D = (X[:, None, :] != X[None, :, :]).sum(-1)
    K = (1-a)**(n-D)*(a/(q-1))**D
    return X, K
def info(f, K, q):
    Pk = np.stack([K[:, f == k].sum(1) for k in range(q)], 1)   # posteriors (rows y)
    pf = np.bincount(f, minlength=q)/len(f)
    return H(pf[None, :])[0] - H(Pk).mean(), Pk
def local_search(f, K, q, max_sweeps=200):
    N = len(f); I, Pk = info(f, K, q); pf = np.bincount(f, minlength=q).astype(float)
    for _ in range(max_sweeps):
        best = (0.0, None)
        Hcur = H(Pk)
        for x in rng.permutation(N):
            old = f[x]
            for k in range(q):
                if k == old: continue
                P2 = Pk.copy(); P2[:, old] -= K[:, x]; P2[:, k] += K[:, x]
                c2 = pf.copy(); c2[old] -= 1; c2[k] += 1
                I2 = H((c2/N)[None, :])[0] - H(P2).mean()
                if I2 - I > best[0] + 1e-15: best = (I2 - I, (x, k))
        if best[1] is None: break
        x, k = best[1]; old = f[x]
        Pk[:, old] -= K[:, x]; Pk[:, k] += K[:, x]; pf[old] -= 1; pf[k] += 1; f[x] = k; I += best[0]
    return f, info(f, K, q)[0]
def seeds(q, n, X, count):
    out = [X[:, 0].copy(), X.sum(1) % q]
    # plurality with lowest-index tie break
    out.append(np.array([np.bincount(r, minlength=q).argmax() for r in X]))
    for _ in range(count):
        if rng.random() < 0.5: out.append(rng.integers(0, q, len(X)))
        else: out.append(rng.permutation(np.arange(len(X)) % q))
        # perturbed dictator
        g = X[:, 0].copy(); idx = rng.choice(len(X), size=max(1, len(X)//10), replace=False); g[idx] = rng.integers(0, q, len(idx)); out.append(g)
    return out
cases = [(3, 5), (4, 4), (3, 6), (5, 4)]
for q, n in cases:
    for a in [0.02, 0.1, 0.25, 0.45*(1-1/q)/0.5]:
        a = min(a, 0.95*(1-1/q))
        X, K = setup(q, n, a)
        dict_val = math.log2(q) - (-a*math.log2(a) - (1-a)*math.log2(1-a)) - a*math.log2(q-1)
        best, bf = -np.inf, None
        nstarts = 8 if q**n <= 256 else 4
        for f0 in seeds(q, n, X, nstarts):
            f, I = local_search(f0.copy(), K, q, max_sweeps=60 if q**n > 300 else 200)
            if I - dict_val > best: best, bf = I - dict_val, f
        # is the best a dictator (up to relabel)?
        isdict = any(len(set(zip(bf, X[:, i]))) == q for i in range(n))
        print(f"q={q} n={n} a={a:.4f}: dictator I = {dict_val:.6f}; best local-search gap = {best:+.3e} "
              f"({'dictator' if isdict else 'non-dictator'}; output law {np.bincount(bf, minlength=q).tolist()})", flush=True)
