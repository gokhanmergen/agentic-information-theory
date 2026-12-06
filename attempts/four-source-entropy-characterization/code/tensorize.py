"""Tensorization test for the support function of the 4-source entropy region.
s_n(w) = (1/n) * upper concave envelope over P(X^n) of
         phi_n(Q) = w0 H(Q) + sum_j w_j H(Q W_j^{(x)n})   evaluated at P_X^{(x)n}.
s_1 is the single-letter (auxiliary U - X) value; s_2 > s_1 would show the single-letter region is not the
whole region in direction w.  Binary X, binary-output channels W_j.  Envelope by LP over a simplex grid."""
import sys, itertools, numpy as np
from scipy.optimize import linprog

def H(p):
    p = np.asarray(p, float); p = p[p > 1e-15]; return float(-(p * np.log2(p)).sum())

def env_at(points, vals, target):
    A = np.vstack([points.T, np.ones(len(points))]); b = np.r_[target, 1.0]
    r = linprog(-vals, A_eq=A, b_eq=b, bounds=(0, None), method="highs")
    return -r.fun

def simplex_grid(dim, m):
    pts = []
    for c in itertools.product(range(m + 1), repeat=dim - 1):
        if sum(c) <= m: pts.append(list(c) + [m - sum(c)])
    return np.array(pts, float) / m

def run(seed, m1=2000, m2=36):
    rng = np.random.default_rng(seed)
    px = rng.uniform(0.15, 0.85); P = np.array([px, 1 - px])
    Ws = [rng.dirichlet([1, 1], size=2) for _ in range(3)]        # 2x2 row-stochastic
    w = rng.normal(size=4)
    phi1 = lambda q: w[0] * H(q) + sum(w[j + 1] * H(q @ Ws[j]) for j in range(3))
    g1 = simplex_grid(2, m1); v1 = np.array([phi1(q) for q in g1])
    s1 = env_at(g1, v1, P)
    W2 = [np.kron(W, W) for W in Ws]
    phi2 = lambda q: w[0] * H(q) + sum(w[j + 1] * H(q @ W2[j]) for j in range(3))
    g2 = simplex_grid(4, m2)
    # add exact product points of the 1-letter optimiser support (fine grid products) to make s2 >= s1 exact-ish
    prod = np.array([np.kron(a, b) for a in g1[::40] for b in g1[::40]])
    g2 = np.vstack([g2, prod])
    v2 = np.array([phi2(q) for q in g2])
    s2 = env_at(g2, v2, np.kron(P, P)) / 2
    return s1, s2, w, P, Ws

if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    for seed in range(a, b):
        s1, s2, w, P, Ws = run(seed)
        flag = "  <-- s2 > s1" if s2 > s1 + 2e-3 else ""
        print(f"seed {seed}: w={np.round(w,2)} s1={s1:.5f} s2={s2:.5f} diff={s2-s1:+.5f}{flag}", flush=True)
