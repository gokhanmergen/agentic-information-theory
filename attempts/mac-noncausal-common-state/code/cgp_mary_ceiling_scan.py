"""Numerical CGP ceiling for the fair M-ary switch (attempt 2026-12-11, claude-opus-5-5).
Generalizes the 2026-12-08 reduction: for every theta in [0,1] and every CGP law,
  theta*A3 + (1-theta)*A4 <= sup_slice [g + theta*d] + (1-theta)(log2 M - 1),
with g = H(S|V1 V2 Y) - I(V1;V2), d = H(Y) - H(S) on a single slice
(S ~ Bern(sigma), V1 - S - V2 on [M], Y = V1 if S=0 else V2).
This script estimates F(theta) = sup_slice[g + theta d] + (1-theta)(L-1) by Nelder-Mead with
random restarts (NOT a certificate) and reports min over a theta grid.
Usage: python3 cgp_mary_ceiling_scan.py M restarts seed [comma-separated thetas]
"""
import sys
import numpy as np
from scipy.optimize import minimize

M = int(sys.argv[1]); R = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]))
L = np.log2(M)


def H(p):
    p = p[p > 1e-300]
    return -(p * np.log2(p)).sum()


def sm(z):
    e = np.exp(z - z.max()); return e / e.sum()


def slice_terms(th):
    sig = 1 / (1 + np.exp(-th[0]))
    PS = np.array([1 - sig, sig])
    P1 = np.array([sm(th[1:1 + M]), sm(th[1 + M:1 + 2 * M])])          # P(v1|s)
    P2 = np.array([sm(th[1 + 2 * M:1 + 3 * M]), sm(th[1 + 3 * M:1 + 4 * M])])  # P(v2|s)
    J = PS[:, None, None] * P1[:, :, None] * P2[:, None, :]  # s,v1,v2
    J4 = np.zeros((2, M, M, M))
    for a in range(M):
        for b in range(M):
            J4[0, a, b, a] = J[0, a, b]; J4[1, a, b, b] = J[1, a, b]
    h = lambda *keep: H(J4.sum(axis=tuple(i for i in range(4) if i not in keep)).ravel())
    g = (h(0, 1, 2, 3) - h(1, 2, 3)) - (h(1) + h(2) - h(1, 2))
    d = h(3) - h(0)
    return g, d


def F(theta):
    best = -9
    for r in range(R):
        x0 = rng.normal(0, 3, 1 + 4 * M)
        res = minimize(lambda t: -(lambda gd: gd[0] + theta * gd[1])(slice_terms(t)), x0,
                       method='Nelder-Mead', options={'maxiter': 20000, 'xatol': 1e-10, 'fatol': 1e-13})
        best = max(best, -res.fun)
    return best + (1 - theta) * (L - 1)


if __name__ == '__main__':
    thetas = [float(t) for t in sys.argv[4].split(',')] if len(sys.argv) > 4 else [0.3, 0.4, 0.5, 0.6, 0.7]
    for theta in thetas:
        print(M, theta, F(theta), flush=True)
