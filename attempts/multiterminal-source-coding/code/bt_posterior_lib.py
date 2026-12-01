"""Shared helpers for the 2026-12-01 claude-opus-5-5 attempt (DSBS Berger-Tung).
Exact posterior-mean ("A,B") representation of Berger-Tung points for DSBS(p), rho = 1-2p:
  U1 -> A = E[S1|U1], U2 -> B = E[S2|U2]  (S_j = (-1)^{X_j}),  A, B zero-mean on [-1,1],
  I(X1X2;U1U2) = E phi(A) + E phi(B) - E_{A x B}[(1+rho A B) log2(1+rho A B)],
  D1 = 1/2 - E_{A x B}|A + rho B|/2,   D2 = 1/2 - E_{A x B}|rho A + B|/2   (A, B independent).
"""
import numpy as np
from scipy.optimize import brentq

def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))

def hinv(y):
    if y <= 0: return 0.0
    if y >= 1: return 0.5
    return brentq(lambda x: h(x) - y, 0.0, 0.5, xtol=1e-15)

def star(a, b): return a * (1 - b) + b * (1 - a)

def phi(a):
    a = np.clip(np.abs(a), 0, 1 - 1e-15)
    return 1 - h((1 + a) / 2)

def psi(x):
    return (1 + x) * np.log2(np.maximum(1 + x, 1e-300))

def bt_point(a, wa, b, wb, rho):
    """Exact BT quantities. Returns (Rsum, R1corner, R2corner, D1, D2)."""
    W = np.outer(wa, wb); AB = np.outer(a, b)
    I12 = (W * psi(rho * AB)).sum()
    IA = (wa * phi(a)).sum(); IB = (wb * phi(b)).sum()
    D1 = 0.5 - 0.5 * (W * np.abs(a[:, None] + rho * b[None, :])).sum()
    D2 = 0.5 - 0.5 * (W * np.abs(rho * a[:, None] + b[None, :])).sum()
    return IA + IB - I12, IA - I12, IB - I12, D1, D2

def twopoint_mix(alpha, beta, c):
    """Mixture (weights c) of zero-mean two-point laws {alpha_k w.p. beta_k/(alpha_k+beta_k), -beta_k otherwise}."""
    vals = np.concatenate([alpha, -beta])
    w = np.concatenate([c * beta / (alpha + beta), c * alpha / (alpha + beta)])
    return vals, w

def mgl_G(r, p):
    """G(r) = 1 - h(p * h^{-1}(1-r)): max of I(X1^n;M)/n given I(X2^n;M)/n = r (n-letter Mrs Gerber)."""
    return 1 - h(star(p, hinv(1 - r)))

def mgl_fano_sum(p, D1, D2=None):
    """New outer bound: R1+R2 >= 2 r*, where r* + G(r*) = 1 - (h(D1)+h(D2))/2."""
    if D2 is None: D2 = D1
    c = 1 - (h(D1) + h(D2)) / 2
    if c <= 0: return 0.0
    return 2 * brentq(lambda r: r + mgl_G(r, p) - c, 0.0, 1.0, xtol=1e-14)

def sdpi_linear_sum(p, D):
    rho = 1 - 2 * p
    return 2 * (1 - h(D)) / (1 + rho ** 2)

def centralized_lower(p, D):
    """Certified-style lower bound on R_{X1X2}(D,D) via Blahut-Arimoto + Blahut's dual bound.
    Distortion d = dH(x1,xh1)+dH(x2,xh2) with target 2D (symmetric optimum => equals R(D,D))."""
    P = np.array([(1 - p) / 2, p / 2, p / 2, (1 - p) / 2])  # x = 2*x1+x2 : 00,01,10,11
    d = np.array([[bin(i ^ j).count('1') for j in range(4)] for i in range(4)], float)
    best = 0.0
    for s in np.geomspace(1e-2, 60, 400):
        q = np.ones(4) / 4
        for _ in range(3000):
            K = q[None, :] * 2.0 ** (-s * d)
            W = K / K.sum(1, keepdims=True)
            qn = P @ W
            if np.abs(qn - q).max() < 1e-14: q = qn; break
            q = qn
        c = (q[None, :] * 2.0 ** (-s * d)).sum(1)
        lam = (P[:, None] * 2.0 ** (-s * d) / c[:, None]).sum(0).max()
        lb = -s * 2 * D - (P * np.log2(c)).sum() - np.log2(lam)
        best = max(best, lb)
    return best
