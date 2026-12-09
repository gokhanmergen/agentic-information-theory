"""Output-hyperplane (w0=0) tensorization test, 2026-12-08 attempt (claude-opus-5-5).
For random binary-input 4-sources and random mixed-sign w=(0,w1,w2,w3) compare
 s1 = one-letter unbinned single-auxiliary support (concave envelope, grid LP),
 s2 = two-letter unbinned single-auxiliary support /2 (grid LP on Delta({0,1}^2)),
 r1 = numerical LOWER estimate of the one-letter binned single-auxiliary region R_1
      (v_j = min(H(Y_j), H(Y_j|V)+t), 0<=t<=I(X;V), V with <=3 posteriors, random search).
Usage: python3 w0_tensorize_vs_r1.py 0 300 > w0_tensorize_vs_r1_0_300.log"""
import sys, itertools, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tensorize import H, env_at, simplex_grid
from scipy.optimize import minimize

def r1_value(P, Ws, w, rng, iters=4000):
    """numerical max over R_1 points at w0=0: v_j=min(H(Y_j), H(Y_j|V)+t), 0<=t<=I(X;V); V has <=3 posteriors."""
    p = P[0]
    HY = [H(P @ W) for W in Ws]
    def val(qs, lam, t):
        hj = [sum(l * H(np.array([q, 1 - q]) @ W) for q, l in zip(qs, lam)) for W in Ws]
        return sum(w[j + 1] * min(HY[j], hj[j] + t) for j in range(3))
    best = -1e9
    hb = lambda q: H([q, 1 - q])
    for _ in range(iters):
        k = rng.integers(1, 4)
        if k == 1:
            qs = [p]; lam = [1.0]
        else:
            qs = list(rng.uniform(0, 1, size=k))
            if rng.random() < 0.3: qs[0] = 0.0
            if rng.random() < 0.3 and k > 1: qs[1] = 1.0
            # weights: solve for mean p with random lam then project
            lam = rng.dirichlet(np.ones(k))
            # adjust: find lam with sum lam q = p via LP-free random rejection
            A = np.vstack([qs, np.ones(k)]); b = np.array([p, 1])
            # minimal-norm correction
            lam = lam + np.linalg.pinv(A) @ (b - A @ lam)
            if (lam < -1e-12).any(): continue
        IXV = hb(p) - sum(l * hb(q) for q, l in zip(qs, lam))
        for t in np.linspace(0, max(IXV, 0), 21):
            best = max(best, val(qs, lam, t))
    return best

def run(seed, m1=1000, m2=30):
    rng = np.random.default_rng(seed)
    px = rng.uniform(0.2, 0.8); P = np.array([px, 1 - px])
    Ws = [rng.dirichlet([1, 1], size=2) for _ in range(3)]
    w = rng.normal(size=4); w[0] = 0.0
    # mixed pattern: ensure not all same sign
    if (w[1:] > 0).all() or (w[1:] < 0).all(): w[1] = -w[1]
    phi1 = lambda q: sum(w[j + 1] * H(q @ Ws[j]) for j in range(3))
    g1 = simplex_grid(2, m1); v1 = np.array([phi1(q) for q in g1])
    s1 = env_at(g1, v1, P)
    W2 = [np.kron(W, W) for W in Ws]
    phi2 = lambda q: sum(w[j + 1] * H(q @ W2[j]) for j in range(3))
    g2 = simplex_grid(4, m2)
    prod = np.array([np.kron(a, b) for a in g1[::25] for b in g1[::25]])
    g2 = np.vstack([g2, prod]); v2 = np.array([phi2(q) for q in g2])
    s2 = env_at(g2, v2, np.kron(P, P)) / 2
    r1 = r1_value(P, Ws, w, rng)
    return s1, s2, r1, w, P, Ws

if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    for seed in range(a, b):
        s1, s2, r1, w, P, Ws = run(seed)
        flag = '  <-- s2>r1' if s2 > r1 + 2e-3 else ''
        print(f'seed {seed}: w={np.round(w,2)} s1={s1:.4f} r1={r1:.4f} s2={s2:.4f} s2-s1={s2-s1:+.4f} s2-r1={s2-r1:+.4f}{flag}', flush=True)
