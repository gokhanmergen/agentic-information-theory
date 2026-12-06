"""Li-Medard check: E[(T_rho f)^q] <= (a^q + (1-a)^q)/2 for balanced Boolean f.
n <= 4: exhaustive over all balanced f (n=4: C(16,8) = 12870); n = 5, 6: swap local search (exchange a 1 and a 0,
best improvement) from 30 random balanced starts.  Grid: a in {0.02, 0.1, 0.2, 0.3, 0.4, 0.48}, q in {1.05, 1.3, 1.6, 1.9, 2}.
Reports max over f of LHS - RHS (should be <= 0, = 0 only at dictators) and the best non-dictator margin."""
import itertools, numpy as np
rng = np.random.default_rng(0)
def kernel(n, a):
    X = np.array(list(itertools.product((0, 1), repeat=n))); D = (X[:, None, :] != X[None, :, :]).sum(-1)
    return (1-a)**(n-D)*a**D, X
def val(f, K, q): return np.mean((K @ f)**q)
def is_dict(f, X): return any(np.array_equal(f, X[:, i]) or np.array_equal(f, 1-X[:, i]) for i in range(X.shape[1]))
for a in (0.02, 0.1, 0.2, 0.3, 0.4, 0.48):
    for q in (1.05, 1.3, 1.6, 1.9, 2.0):
        rhs = (a**q + (1-a)**q)/2; out = []
        for n in (2, 3, 4):
            K, X = kernel(n, a); N = 2**n; best = -1; bestnd = -1
            for S in itertools.combinations(range(N), N//2):
                f = np.zeros(N); f[list(S)] = 1; v = val(f, K, q) - rhs
                best = max(best, v)
                if not is_dict(f, X): bestnd = max(bestnd, v)
            out.append(f"n={n}: max {best:+.1e}, non-dict {bestnd:+.2e}")
        for n in (5, 6):
            K, X = kernel(n, a); N = 2**n; bestnd = -1; best = -1
            for _ in range(30 if n == 5 else 12):
                f = np.zeros(N); f[rng.permutation(N)[:N//2]] = 1
                while True:
                    cur = val(f, K, q); ones = np.nonzero(f)[0]; zeros = np.nonzero(1-f)[0]; bv, bm = cur, None
                    for i in ones:
                        for j in zeros:
                            f[i], f[j] = 0, 1; v = val(f, K, q)
                            if v > bv + 1e-15: bv, bm = v, (i, j)
                            f[i], f[j] = 1, 0
                    if bm is None: break
                    f[bm[0]], f[bm[1]] = 0, 1
                v = val(f, K, q) - rhs; best = max(best, v)
                if not is_dict(f, X): bestnd = max(bestnd, v)
            out.append(f"n={n} (local): max {best:+.1e}, non-dict {bestnd:+.2e}")
        print(f"a={a} q={q}: " + " | ".join(out), flush=True)
