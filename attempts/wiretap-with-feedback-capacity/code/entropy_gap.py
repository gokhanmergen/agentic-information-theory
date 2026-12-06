"""Equal-crossover independent BSC pair Y = X+B, Z = X+E (B,E iid Bern(p)) with causal output feedback.
For a distribution P_T over deterministic n-step feedback strategies T = (t_1,...,t_n), t_i: {0,1}^{i-1} -> {0,1},
compute G_n(P_T) = [H(Y^n) - H(Z^n)] / n  and maximise it (projected gradient ascent, multistart).
Usage: python entropy_gap.py n p starts"""
import sys, itertools, numpy as np

def strategies(n):
    tables = [list(itertools.product((0, 1), repeat=2 ** i)) for i in range(n)]
    return list(itertools.product(*tables))

def out_laws(n, p):
    S = strategies(n); ys = list(itertools.product((0, 1), repeat=n))
    PY = np.zeros((len(S), 2 ** n)); PZ = np.zeros((len(S), 2 ** n))
    for s, T in enumerate(S):
        for yi, y in enumerate(ys):
            xs = []; pr = 1.0
            for i in range(n):
                idx = int("".join(map(str, y[:i])), 2) if i else 0
                x = T[i][idx]; xs.append(x)
                pr *= p if y[i] != x else 1 - p
            PY[s, yi] += pr
            # Z given the y-path: z_i = x_i + e_i independently
            for zi, z in enumerate(ys):
                q = np.prod([p if z[i] != xs[i] else 1 - p for i in range(n)])
                PZ[s, zi] += pr * q
    return PY, PZ

def H(v):
    v = v[v > 1e-300]; return float(-(v * np.log2(v)).sum())

def gap(w, PY, PZ, n):
    return (H(w @ PY) - H(w @ PZ)) / n

def grad(w, PY, PZ, n):
    qy = w @ PY; qz = w @ PZ
    return (-(PY @ np.log2(np.maximum(qy, 1e-300))) + (PZ @ np.log2(np.maximum(qz, 1e-300)))) / n

def proj(v):
    u = np.sort(v)[::-1]; c = np.cumsum(u); k = np.nonzero(u * np.arange(1, len(u) + 1) > c - 1)[0][-1]
    return np.maximum(v - (c[k] - 1) / (k + 1), 0)

def maximise(PY, PZ, n, starts, rng):
    from scipy.optimize import minimize
    m = PY.shape[0]
    def f(th):
        w = np.exp(th - th.max()); w /= w.sum()
        g = grad(w, PY, PZ, n)
        return -gap(w, PY, PZ, n), -(w * (g - w @ g))
    best = (-np.inf, None)
    for s in range(starts):
        th0 = rng.normal(size=m) * (3 if s % 2 else 0.5)
        r = minimize(f, th0, jac=True, method="L-BFGS-B", options={"maxiter": 5000})
        if -r.fun > best[0]:
            w = np.exp(r.x - r.x.max()); best = (-r.fun, w / w.sum())
    return best

if __name__ == "__main__":
    n, p, starts = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    PY, PZ = out_laws(n, p); rng = np.random.default_rng(0)
    best = maximise(PY, PZ, n, starts, rng)
    h = lambda q: -q*np.log2(q)-(1-q)*np.log2(1-q)
    print(f"n={n} p={p}: strategies={PY.shape[0]}, max (H(Y^n)-H(Z^n))/n >= {best[0]:.6f};  h(p)={h(p):.4f}, h(p*p)-h(p)={h(2*p*(1-p))-h(p):.4f}", flush=True)
    S = strategies(n)
    for t in np.argsort(best[1])[::-1][:6]: print("   weight", round(best[1][t], 4), "strategy", S[t])
