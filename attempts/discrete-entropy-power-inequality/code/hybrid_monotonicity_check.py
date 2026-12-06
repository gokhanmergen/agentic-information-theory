"""Numerical sanity check of the hybrid (R x Z/r) entropy monotonicity lemma.

For an integer law p with finite support and an integer r >= 1, put
V_i = (X_i/r + U_i, X_i mod r) with U_i ~ Unif[0,1).  The mixed entropy of
V_1+...+V_k (Lebesgue x counting reference) equals
    h_k = H(S_k + r J_k | F_k),
J_k = floor(sum U_i), F_k = frac(sum U_i), and P(J_k=j | F_k=f) = IH_k(j+f),
the Irwin-Hall density (F_k is uniform).  We check
    (a) h_{n+1} - h_n >= b_n + H(S_{n+1} mod r) - H(S_n mod r) >= b_n,
    (b) H(S_{n+1}) - H(S_n) >= b_n - min(1, n tau_r(S_{n+1})) log(n+1),
with b_n = 0.5 log((n+1)/n), on random and structured laws.
Parameters: seed 20261206, 300 random laws, support in [0,40), r in {1,2,3,5},
n in {1,2,3,4}; Gauss-Legendre with 400 nodes on [0,1] for the f-integral.
Deterministic; prints the minimum slacks.
"""
import numpy as np
from math import comb, factorial, log

GL_X, GL_W = np.polynomial.legendre.leggauss(400)
FS = 0.5 * (GL_X + 1.0)
FW = 0.5 * GL_W


def irwin_hall(k, x):
    x = np.asarray(x, float)
    out = np.zeros_like(x)
    for i in range(k + 1):
        t = np.clip(x - i, 0.0, None)
        out += (-1) ** i * comb(k, i) * t ** (k - 1) * (x >= i)
    out /= factorial(k - 1)
    out[(x < 0) | (x > k)] = 0.0
    return out


def ent(v):
    v = v[v > 0]
    return float(-(v * np.log(v)).sum())


def conv_pow(p, k):
    out = np.array([1.0])
    for _ in range(k):
        out = np.convolve(out, p)
    return out


def mixed_entropy(p, r, k):
    s = conv_pow(p, k)                      # law of S_k on 0..len-1
    tot = 0.0
    for f, w in zip(FS, FW):
        wj = irwin_hall(k, np.arange(k) + f)   # P(J=j | F=f), j=0..k-1
        z = np.zeros(len(s) + r * (k - 1))
        for j in range(k):
            z[r * j:r * j + len(s)] += wj[j] * s
        tot += w * ent(z)
    return tot


def residue_entropy(s, r):
    return ent(np.bincount(np.arange(len(s)) % r, weights=s, minlength=r))


def tau(s, r):
    a = np.concatenate([s, np.zeros(r)])
    b = np.concatenate([np.zeros(r), s])
    return 0.5 * np.abs(a - b).sum()


def laws(rng):
    for _ in range(300):
        L = rng.integers(2, 40)
        p = rng.random(L) ** rng.choice([1, 3, 8])
        p[rng.random(L) < 0.4] = 0
        if p.sum() == 0:
            p[0] = 1
        yield p / p.sum()
    # structured: nearly-even law of 2026-12-02-codex-open-entropy, Bernoulli
    for L in (5, 15):
        p = np.zeros(2 * L + 1); p[0:2 * L:2] = 0.95 / L; p[1] += 0.05
        yield p
    yield np.array([0.5, 0.5])


def main():
    rng = np.random.default_rng(20261206)
    worst_a = worst_b = np.inf
    for p in laws(rng):
        for r in (1, 2, 3, 5):
            h = {k: mixed_entropy(p, r, k) for k in range(1, 6)}
            for n in range(1, 5):
                bn = 0.5 * log((n + 1) / n)
                sn, sn1 = conv_pow(p, n), conv_pow(p, n + 1)
                gain = residue_entropy(sn1, r) - residue_entropy(sn, r)
                worst_a = min(worst_a, h[n + 1] - h[n] - bn - gain)
                rhs = bn - min(1.0, n * tau(sn1, r)) * log(n + 1)
                worst_b = min(worst_b, ent(sn1) - ent(sn) - rhs)
    print(f"min slack (a) hybrid monotonicity incl. residue gain: {worst_a:.3e}")
    print(f"min slack (b) overlap transfer bound:                 {worst_b:.3e}")


if __name__ == "__main__":
    main()
