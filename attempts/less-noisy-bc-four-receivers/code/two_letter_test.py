"""Two-letter tensorization test for the 4-level superposition region (Claim 1 of the
attempt file: the Statement holds for W iff h_sup(W^{(x)n}, lam) = n h_sup(W, lam) for
all n and all lam; by Claim 3 only strictly increasing lam matter).

h2_lower = support of Sup4(W (x) W) in direction lam, computed by the nested
upper-concave-envelope formula on a FINITE CLOUD of input laws on {0,1}^2:
  * all product laws Bern(a) x Bern(b), a, b on a 1-D grid of m points,
  * all laws on the simplex grid of step 1/G.
Envelopes over a finite cloud are achievable values (mixtures of cloud points), so
h2_lower <= h_sup(W (x) W, lam) rigorously up to float error.
h1 = 1-D grid value of h_sup(W, lam) (also a lower bound; its grid error is tiny).
A violation would be h2_lower > 2 h1 + (upper-bound error on h1).  We only report
the numbers: h2_lower - 2*h1 <= 0 is NOT a proof of tensorization (finite cloud).

usage: python two_letter_test.py
"""
import sys
import numpy as np
from scipy.spatial import ConvexHull
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from ln4_core import sup_support, bsc, bec, xlogx


def cloud(m=61, G=20):
    a = np.linspace(0, 1, m)
    A, B = np.meshgrid(a, a, indexing="ij")
    A, B = A.ravel(), B.ravel()
    prod = np.stack([(1 - A) * (1 - B), (1 - A) * B, A * (1 - B), A * B], axis=1)
    pts = []
    for i in range(G + 1):
        for j in range(G + 1 - i):
            for k in range(G + 1 - i - j):
                pts.append([i, j, k, G - i - j - k])
    simp = np.array(pts, float) / G
    P = np.vstack([prod, simp])
    # dedupe
    P = np.unique(np.round(P, 12), axis=0)
    return P


def mi_cloud(W2, P):
    py = P @ W2
    Hy = -xlogx(py).sum(axis=1)
    Hrow = -xlogx(W2).sum(axis=1)
    return Hy - P @ Hrow


def uce_cloud(P, f, chunk=2000):
    X = np.column_stack([P[:, 1:], f])  # 3 free coords + value
    hull = ConvexHull(X, qhull_options="Qt Qx")
    eq = hull.equations  # n . x + c <= 0 inside
    up = eq[eq[:, 3] > 1e-12]
    out = np.empty(len(P))
    for s in range(0, len(P), chunk):
        Y = P[s:s + chunk, 1:]
        vals = (-up[:, 4][None, :] - Y @ up[:, :3].T) / up[:, 3][None, :]
        out[s:s + chunk] = vals.min(axis=1)
    return np.maximum(out, f)


def h2_lower(Ws, lam, P):
    W2s = [np.kron(W, W) for W in Ws]
    I = [mi_cloud(W2, P) for W2 in W2s]
    g = np.zeros(len(P))
    for l in range(len(Ws) - 1):
        g = uce_cloud(P, g + lam[l] * I[l] - lam[l + 1] * I[l + 1])
    return (g + lam[-1] * I[-1]).max()


if __name__ == "__main__":
    P = cloud()
    print("cloud size", len(P))
    chans = {
        "A: BEC.25,BEC.3,BSC.1,BSC.12": [bec(.25), bec(.3), bsc(.1), bsc(.12)],
        "A': BEC.3,BEC.34,BSC.1,BSC.105": [bec(.3), bec(.34), bsc(.1), bsc(.105)],
        "deg: BSC.02,.05,.1,.2": [bsc(.02), bsc(.05), bsc(.1), bsc(.2)],
    }
    lams = [(1, 2, 3, 4), (1, 3, 3.5, 4), (1, 1.2, 1.4, 1.6), (0.2, 1, 1.1, 1.3),
            (1, 1.1, 3, 3.3)]
    for name, Ws in chans.items():
        for lam in lams:
            lam = np.array(lam, float)
            h1 = sup_support(Ws, lam, N=20001)
            h2 = h2_lower(Ws, lam, P)
            print("%-32s lam=%-22s 2h1=%.6f h2_lower=%.6f diff=%+.2e" %
                  (name, lam, 2 * h1, h2, h2 - 2 * h1), flush=True)
