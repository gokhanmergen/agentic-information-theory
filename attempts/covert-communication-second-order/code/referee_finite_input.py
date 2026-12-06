"""Independent numerical checks for the finite-input covert claim
(attempts/covert-communication-second-order/2026-12-03-codex-scheduled.md).

Part A  Exact (rational) re-derivation of the four-input geometry example:
        Bob divergences/variances in bits, warden Gram matrix in L^2(Q0),
        the minimum-norm face, F_s, and the extreme second-order variances.
        A brute-force LP over random b in the slice is an extra cross-check.
Part B  Large-n check of the sparse-output lemma, eq. (1), for a TWO-label
        composition (labels with distinct, non-orthogonal likelihood
        directions, so the without-replacement label sampling matters).
        ||f - l||_2^2 = ||f||^2 - 2<f,l> + ||l||^2 is computed exactly in
        floating point from the overlap (contingency) table of two
        independent uniform words of the same composition:
            ||f||^2 = E prod_{i,k>=1} (1+G_ik)^{N_ik},
            <f,l>   = prod_i (1+(Gq)_i)^{m_i},
            ||l||^2 = (1 + q^T G q)^n.
        The binary (one-label) case is cross-checked against the orthogonal
        formula sum_j C(n,j) u^j (c_j - q^j)^2 of 2026-12-02-codex-open-quantum.

Run: python3 referee_finite_input.py   (numpy, scipy; about 1 minute)
"""

from fractions import Fraction as F
from math import comb, lgamma, log, log2, sqrt
import itertools

import numpy as np
from scipy.special import gammaln


# ---------------------------------------------------------------- Part A
def part_a():
    q0 = [F(1, 3)] * 3
    a = [F(1), F(-1), F(0)]
    j = [F(1), F(1), F(-2)]
    comb_ = lambda x, y, s, t: [s * xi + t * yi for xi, yi in zip(x, y)]
    u = [comb_(a, j, F(1, 4), F(1, 8)), comb_(a, j, F(1, 4), F(-1, 8)),
         comb_(a, j, F(1, 4), F(0)), comb_(a, j, F(1, 2), F(1, 8))]
    Q = [[q * (1 + ui) for q, ui in zip(q0, row)] for row in u]
    for row in Q:
        assert all(x > 0 for x in row) and sum(row) == 1
    ip = lambda x, y: sum(q * xi * yi for q, xi, yi in zip(q0, x, y))
    G = [[ip(x, y) for y in u] for x in u]
    P0 = [F(1, 2), F(1, 8), F(1, 4), F(1, 8)]
    P = [[F(1, 2), F(1, 2), 0, 0]] * 2 + [[F(1), 0, 0, 0]] * 2
    d, v = [], []
    for row in P:
        llr = [(p, log2(p / p0)) for p, p0 in zip(row, P0) if p > 0]
        D = sum(float(p) * l for p, l in llr)
        V = sum(float(p) * l * l for p, l in llr) - D * D
        d.append(D)
        v.append(V)
    print("A: Bob d (bits) =", d, " v (bits^2) =", [round(x, 12) for x in v])
    print("A: warden Gram matrix in L2(Q0):")
    for r in G:
        print("    ", [str(x) for x in r])
    # ||Ub||^2 on the slice sum b = 1 (all d_i = 1 bit)
    norm2 = lambda b: sum(b[i] * b[k] * G[i][k] for i in range(4) for k in range(4))
    # claimed minimizers: b1 = b2 = t, b3 = 1 - 2t, b4 = 0, value ||a||^2/16
    target = ip(a, a) / 16
    for t in [F(0), F(1, 7), F(1, 4), F(1, 2)]:
        assert norm2([t, t, 1 - 2 * t, F(0)]) == target
    # exact identity ||Ub||^2 - target = (1+b4)^2/16 ||a||^2 - ||a||^2/16
    #                                   + (b1-b2+b4)^2 ||j||^2/64 >= 0
    rng = np.random.default_rng(20261206)
    worst = None
    for _ in range(20000):
        x = rng.dirichlet(np.ones(4))
        b = [F(int(round(1e6 * xi)), 10**6) for xi in x[:3]]
        b.append(1 - sum(b))
        if b[3] < 0:
            continue
        gap = norm2(b) - target
        expected = ((1 + b[3]) ** 2 - 1) * ip(a, a) / 16 + (b[0] - b[1] + b[3]) ** 2 * ip(j, j) / 64
        assert gap == expected and gap >= 0
        worst = gap if worst is None else min(worst, gap)
    print("A: min-norm value ||a||^2/16 =", target, "; 20000 random slice points, min gap =", float(worst))
    # F_s = L * {b1=b2=t, b3=1-2t, b4=0}, L = s/c, c = ||a||/4; v.b = 2t L
    for s in [1.0, 2.0]:
        c = sqrt(float(ip(a, a))) / 4
        L = s / c
        print(f"A: s={s}: L = {L:.6f} bits/sqrt(n), min v.b = 0, max v.b = {L:.6f} (= 4s/||a||)")
    # key need e.b - L (Claim 2) along the face; e_i = D(Q_i||Q0) in bits
    e = [sum(float(qq) * log2(float(qq / q)) for qq, q in zip(row, q0)) for row in Q]
    print("A: warden divergences e_i (bits) =", [round(x, 6) for x in e])
    for t in [0.0, 0.5]:
        b = [t, t, 1 - 2 * t, 0.0]
        print(f"A: face point t={t}: e.b - d.b = {sum(x*y for x,y in zip(e,b)) - 1:+.6f} (per unit d.b)")


# ---------------------------------------------------------------- Part B
def log_fact(x):
    return gammaln(np.asarray(x, dtype=float) + 1.0)


def fnorm2_two_labels(n, m1, m2, G, cap=30):
    """E prod (1+G_ik)^{N_ik} for two uniform words of composition (n-m1-m2, m1, m2)."""
    m0 = n - m1 - m2
    r = np.arange(min(cap, max(m1, m2)) + 1)
    N11, N12, N21, N22 = np.meshgrid(r, r, r, r, indexing="ij")
    N10 = m1 - N11 - N12
    N20 = m2 - N21 - N22
    N01 = m1 - N11 - N21
    N02 = m2 - N12 - N22
    N00 = m0 - N01 - N02
    ok = (N11 <= m1) & (N12 <= m2) & (N21 <= m1) & (N22 <= m2)
    ok &= (N10 >= 0) & (N20 >= 0) & (N01 >= 0) & (N02 >= 0) & (N00 >= 0)
    cells = [N00, N01, N02, N10, N11, N12, N20, N21, N22]
    cells = [np.where(ok, x, 0) for x in cells]
    margins = [m0, m1, m2]
    const = 2 * sum(lgamma(x + 1) for x in margins) - lgamma(n + 1)
    logp = const - sum(log_fact(x) for x in cells)
    logw = (cells[4] * log(1 + G[0][0]) + cells[5] * log(1 + G[0][1])
            + cells[7] * log(1 + G[1][0]) + cells[8] * log(1 + G[1][1]))
    p = np.exp(np.where(ok, logp, -np.inf))
    mass = p.sum()
    val = (p * np.exp(logw)).sum()
    return val, mass


def l2_gap_two_labels(n, m1, m2, G):
    f2, mass = fnorm2_two_labels(n, m1, m2, G)
    q = np.array([m1, m2]) / n
    Gm = np.array(G, dtype=float)
    Gq = Gm @ q
    cross = (1 + Gq[0]) ** m1 * (1 + Gq[1]) ** m2
    l2 = (1 + q @ Gm @ q) ** n
    return f2 - 2 * cross + l2, mass


def binary_orthogonal(n, w, uu):
    q = w / n
    tot = 0.0
    for jj in range(2, w + 1):
        cj = comb(w, jj) / comb(n, jj)
        tot += comb(n, jj) * uu**jj * (cj - q**jj) ** 2
    for jj in range(w + 1, min(n, 200) + 1):
        tot += comb(n, jj) * uu**jj * q ** (2 * jj)
    return tot


def part_b():
    # warden rows of the example: labels 1 and 2 (u = a/4 +- j/8), Q0 uniform on 3 letters
    G = [[1 / 24 + 1 / 32, 1 / 24 - 1 / 32], [1 / 24 - 1 / 32, 1 / 24 + 1 / 32]]
    print("B: Gram matrix of the two labels:", G)
    # cross-check of the implementation in the one-label case (m2 = 0)
    for n, w in [(400, 20), (1600, 40)]:
        gap, mass = l2_gap_two_labels(n, w, 0, G)
        ref = binary_orthogonal(n, w, G[0][0])
        print(f"B: one-label check n={n} w={w}: overlap-table {gap:.6e} vs orthogonal {ref:.6e}, mass {mass:.15f}")
    print("B:   n     m1   m2   n*||f-l||_2^2   table mass")
    for n in [100, 400, 1600, 6400, 25600, 102400]:
        m1 = int(round(2.0 * sqrt(n)))
        m2 = int(round(1.0 * sqrt(n)))
        gap, mass = l2_gap_two_labels(n, m1, m2, G)
        print(f"B: {n:6d} {m1:4d} {m2:4d}   {n * gap:.6f}      {mass:.15f}")


if __name__ == "__main__":
    part_a()
    part_b()
