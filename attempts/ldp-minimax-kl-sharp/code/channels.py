"""Weighted subset channels and the local covariance at boundary points of the simplex.

A weighted subset channel on [k] with weights mu_S >= 0 (S ranges over subsets) is
    W(S | x) = mu_S * (E if x in S else 1),          E = e^eps,
normalised by  sum_S mu_S p_S(x) = 1  for every x.  Every eps-LDP channel is a post-processing
(Blackwell garbling) of such a channel (Kairouz-Oh-Viswanath 2016, extremal-cone argument).
The symmetric s-Subset-Selection channel of Ye-Barg / Wang et al. is mu_S = c_s [|S| = s].
A "layer mixture" with weights lam_s puts mu_S = lam_s c_s on |S| = s: the direct sum
sum_s lam_s Q_s (output (s, S)), which is eps-LDP but not an IsSubsetSelection channel unless
it is supported on one layer.

At a point P0 of the simplex with zero set Z, the efficient covariance of sqrt(n)(hat P - P0)
is  M^{-1} - P0 P0^T  with  M = sum_S mu_S p_S p_S^T / (p_S . P0);  its Z-block (M^{-1})_{ZZ}
is the covariance of the boundary Gaussian experiment.
"""
import itertools
from math import comb
import numpy as np


def layer_weights(k, E, lam):
    """lam: dict s -> weight (summing to 1).  Returns list of (S as tuple, mu_S)."""
    out = []
    for s, l in lam.items():
        if l == 0:
            continue
        c = 1.0 / (comb(k, s) + (E - 1) * comb(k - 1, s - 1))
        for S in itertools.combinations(range(k), s):
            out.append((S, l * c))
    return out


def design_weights(k, E, s, subsets, mult=None):
    """A (possibly non-uniform) s-uniform regular design given as a list of subsets with
    multiplicities; returns normalised (S, mu_S)."""
    if mult is None:
        mult = [1.0] * len(subsets)
    deg = np.zeros(k)
    for S, m in zip(subsets, mult):
        for x in S:
            deg[x] += m
    assert np.allclose(deg, deg[0]), "design not regular"
    tot = sum(mult)
    c = 1.0 / (tot + (E - 1) * deg[0])
    return [(tuple(S), c * m) for S, m in zip(subsets, mult)]


def pvec(k, E, S):
    p = np.ones(k)
    p[list(S)] = E
    return p


def check_normalised(k, E, mus):
    tot = np.zeros(k)
    for S, mu in mus:
        tot += mu * pvec(k, E, S)
    return np.max(np.abs(tot - 1))


def Mmatrix(k, E, mus, P0):
    M = np.zeros((k, k))
    for S, mu in mus:
        p = pvec(k, E, S)
        M += mu * np.outer(p, p) / (p @ P0)
    return M


def local_cov(k, E, mus, P0, Z):
    M = Mmatrix(k, E, mus, P0)
    Minv = np.linalg.inv(M)
    return Minv[np.ix_(Z, Z)]


def vertex_cov(k, E, mus, j=0):
    P0 = np.zeros(k); P0[j] = 1.0
    Z = [a for a in range(k) if a != j]
    return local_cov(k, E, mus, P0, Z)


def exch_params(S):
    """For an exchangeable covariance aI+bJ return (diag, rho)."""
    d = S.shape[0]
    diag = np.mean(np.diag(S))
    off = (S.sum() - np.trace(S)) / (d * (d - 1)) if d > 1 else 0.0
    return diag, off / diag
