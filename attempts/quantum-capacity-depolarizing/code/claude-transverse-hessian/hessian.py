#!/usr/bin/env python3
r"""Transverse Hessian of the complete-BKM gap of D_p versus its complement.

For a reference R (dim dR) and the qubit depolarizing channel N = D_p with Kraus
operators sqrt(a) I, sqrt(b) X, sqrt(b) Y, sqrt(b) Z (a = 1-p, b = p/3), set

    DJ(sigma, X) = J_BKM((id x N)(X) || (id x N)(sigma)) - J_BKM((id x N^c)(X) || (id x N^c)(sigma)).

Complete less-noisy order N^c >=_cln N holds iff DJ <= 0 for all R, sigma > 0, traceless X.
DJ vanishes on the product manifold  sigma = tau x omega,  X = H x omega, together with its
first variation (Lemma in the attempt file).  Hence along any line
    sigma + e S,  X + e Y
we have DJ = e^2 q(S, Y) + O(e^3), and q is a quadratic form in v = (S, Y).
A positive eigenvalue of q at some base point (tau, omega, H) disproves c.l.n. at that p.

Two evaluators of q are provided.  `qform` (symmetric second differences + Richardson) is
kept only as a cross-check: it is unreliable near rank-deficient bases.  `qform_exact` uses the
closed-form second-order coefficient (divided differences of log, Opitz formula) and is the one
used by all scans.  The quadratic-form matrix is built by polarization.  Float64 throughout.
Run from this directory, e.g.  python3 scan_above_pstar.py 0.2356
"""
import numpy as np

I2 = np.eye(2, dtype=complex)
PX = np.array([[0, 1], [1, 0]], dtype=complex)
PY = np.array([[0, -1j], [1j, 0]], dtype=complex)
PZ = np.array([[1, 0], [0, -1]], dtype=complex)


def kraus(p):
    a, b = 1 - p, p / 3
    return [np.sqrt(a) * I2, np.sqrt(b) * PX, np.sqrt(b) * PY, np.sqrt(b) * PZ]


def apply_B(M, K, dR):
    """(id_R x N)(M), M on C^dR x C^2."""
    out = np.zeros_like(M)
    for k in K:
        Kk = np.kron(np.eye(dR), k)
        out += Kk @ M @ Kk.conj().T
    return out


def apply_E(M, K, dR):
    """(id_R x N^c)(M) on C^dR x C^4: entry ((r,i),(s,j)) = Tr_A[(1 x K_i) M (1 x K_j)^dag]_{r s}."""
    n = len(K)
    out = np.zeros((dR * n, dR * n), dtype=complex)
    M4 = M.reshape(dR, 2, dR, 2)
    for i in range(n):
        for j in range(n):
            # (1 x K_i) M (1 x K_j)^dag, then partial trace over A
            blk = np.einsum('ab,rbsc,dc->rasd', K[i], M4, K[j].conj())
            pt = np.einsum('rasa->rs', blk)
            out[i::n, j::n] = pt  # index (r, i) -> r*n + i
    return out


def bkm(X, S):
    lam, U = np.linalg.eigh(S)
    Xt = U.conj().T @ X @ U
    la = lam[:, None]
    lb = lam[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        w = np.log(la / lb) / (la - lb)
    close = np.abs(la - lb) <= 1e-12 * np.maximum(la, lb)
    w = np.where(close, 2.0 / (la + lb), w)
    return float(np.real(np.sum(np.abs(Xt) ** 2 * w)))


def dJ(sigma, X, K, dR):
    return bkm(apply_B(X, K, dR), apply_B(sigma, K, dR)) - bkm(apply_E(X, K, dR), apply_E(sigma, K, dR))


def herm_basis(d, traceless=True):
    """Orthonormal (Hilbert-Schmidt) basis of (traceless) Hermitian d x d matrices."""
    B = []
    for i in range(d):
        for j in range(i + 1, d):
            M = np.zeros((d, d), dtype=complex); M[i, j] = M[j, i] = 1 / np.sqrt(2); B.append(M)
            M = np.zeros((d, d), dtype=complex); M[i, j] = -1j / np.sqrt(2); M[j, i] = 1j / np.sqrt(2); B.append(M)
    if traceless:
        for k in range(1, d):
            M = np.zeros((d, d), dtype=complex)
            M[np.arange(k), np.arange(k)] = 1
            M[k, k] = -k
            B.append(M / np.sqrt(k * (k + 1)))
    else:
        for k in range(d):
            M = np.zeros((d, d), dtype=complex); M[k, k] = 1; B.append(M)
    return B


def qform(sigma, X, K, dR, basis, h=2e-3):
    """Matrix of q(v) = lim DJ(sigma + e S, X + e Y)/e^2, v = (S, Y) in basis x basis."""
    m = len(basis)
    V = [(Bk, 0 * Bk) for Bk in basis] + [(0 * Bk, Bk) for Bk in basis]
    n = len(V)

    def q(S, Y):
        def f(e):
            return dJ(sigma + e * S, X + e * Y, K, dR)
        q1 = (f(h) + f(-h)) / (2 * h * h)
        q2 = (f(h / 2) + f(-h / 2)) / (2 * (h / 2) ** 2)
        return (4 * q2 - q1) / 3

    diag = np.array([q(*V[i]) for i in range(n)])
    Qm = np.diag(diag)
    for i in range(n):
        for j in range(i + 1, n):
            qq = q(V[i][0] + V[j][0], V[i][1] + V[j][1])
            Qm[i, j] = Qm[j, i] = (qq - diag[i] - diag[j]) / 2
    return Qm


def base_point(rt, rw, theta, dR=2):
    """tau = (I + rt Z)/2 on R (dR=2), omega = (I + rw Z)/2 on A, H = cos(theta) X + sin(theta) Z."""
    tau = (I2 + rt * PZ) / 2
    om = (I2 + rw * PZ) / 2
    H = np.cos(theta) * PX + np.sin(theta) * PZ
    return np.kron(tau, om), np.kron(H, om)


def lam_max(p, rt, rw, theta, h=2e-3):
    K = kraus(p)
    sigma, X = base_point(rt, rw, theta)
    basis = herm_basis(4)
    Qm = qform(sigma, X, K, 2, basis, h=h)
    ev, evec = np.linalg.eigh(Qm)
    return ev[-1], evec[:, -1], Qm



# ---------------------------------------------------------------------------
# Exact second-order coefficient (no finite differences).
# For g(e) = J(X + e Y || sigma + e S) = int_0^inf Tr[X_e G_e X_e G_e] ds, G = (sigma + s)^{-1},
#   g(e) = g(0) + e g1 + e^2 c2 + ...,
#   c2 = int { Tr[YGYG] + 2Tr[XGXGSGSG] + Tr[XGSGXGSG] - 2Tr[YGSGXG] - 2Tr[YGXGSG] } ds.
# In the eigenbasis of sigma, int_0^inf prod_{i=1}^k (l_i + s)^{-1} ds = (-1)^k [l_1..l_k] log.
# ---------------------------------------------------------------------------
from scipy.linalg import logm
import warnings
warnings.filterwarnings('ignore', message='logm result may be inaccurate')
from functools import lru_cache
import itertools


def _dd_log(ls):
    """Divided difference [l_1,...,l_k] log via the Opitz bidiagonal formula."""
    k = len(ls)
    if k == 1:
        return np.log(ls[0])
    T = np.diag(np.array(ls, dtype=float)) + np.diag(np.ones(k - 1), 1)
    return float(np.real(logm(T)[0, k - 1]))


def dd_tensors(lam):
    n = len(lam)
    cache = {}

    def dd(idx):
        key = tuple(sorted(round(lam[i], 15) for i in idx))
        if key not in cache:
            cache[key] = _dd_log([lam[i] for i in idx])
        return cache[key]
    D2 = np.array([[dd((a, b)) for b in range(n)] for a in range(n)])
    D3 = np.empty((n, n, n))
    for a, b, c in itertools.product(range(n), repeat=3):
        D3[a, b, c] = dd((a, b, c))
    D4 = np.empty((n, n, n, n))
    for a, b, c, d in itertools.product(range(n), repeat=4):
        D4[a, b, c, d] = dd((a, b, c, d))
    return D2, D3, D4


class Expander:
    """Second-order coefficient of J(X + eY || sigma + eS) at fixed (sigma, X) for one output."""

    def __init__(self, sigma, X):
        lam, U = np.linalg.eigh(sigma)
        self.U = U
        self.X = U.conj().T @ X @ U
        self.D2, self.D3, self.D4 = dd_tensors(lam)

    def c2(self, S, Y):
        U = self.U
        S = U.conj().T @ S @ U
        Y = U.conj().T @ Y @ U
        X = self.X
        t = np.einsum('ab,ba,ab->', Y, Y, self.D2)                      # Tr YGYG  (k=2, sign +)
        t += 2 * np.einsum('ab,bc,cd,da,abcd->', X, X, S, S, self.D4)    # 2 Tr XGXGSGSG (k=4, +)
        t += np.einsum('ab,bc,cd,da,abcd->', X, S, X, S, self.D4)        # Tr XGSGXGSG (k=4, +)
        t += 2 * np.einsum('ab,bc,ca,abc->', Y, S, X, self.D3)           # -2 Tr YGSGXG, int = -[..] => +2
        t += 2 * np.einsum('ab,bc,ca,abc->', Y, X, S, self.D3)           # -2 Tr YGXGSG => +2
        return float(np.real(t))


def qform_exact(sigma, X, K, dR, basis):
    eB = Expander(apply_B(sigma, K, dR), apply_B(X, K, dR))
    eE = Expander(apply_E(sigma, K, dR), apply_E(X, K, dR))

    def q(S, Y):
        return (eB.c2(apply_B(S, K, dR), apply_B(Y, K, dR))
                - eE.c2(apply_E(S, K, dR), apply_E(Y, K, dR)))
    V = [(Bk, 0 * Bk) for Bk in basis] + [(0 * Bk, Bk) for Bk in basis]
    n = len(V)
    diag = np.array([q(*V[i]) for i in range(n)])
    Qm = np.diag(diag)
    for i in range(n):
        for j in range(i + 1, n):
            qq = q(V[i][0] + V[j][0], V[i][1] + V[j][1])
            Qm[i, j] = Qm[j, i] = (qq - diag[i] - diag[j]) / 2
    return Qm


def lam_max_exact(p, rt, rw, theta):
    K = kraus(p)
    sigma, X = base_point(rt, rw, theta)
    Qm = qform_exact(sigma, X, K, 2, herm_basis(4))
    ev, evec = np.linalg.eigh(Qm)
    return ev, evec, Qm


def threshold(rt, rw, theta, lo=0.20, hi=0.25, tol=1e-6, rel=1e-9):
    """Largest p in [lo, hi] (by bisection) with a positive transverse-Hessian eigenvalue."""
    def pos(p):
        ev, _, _ = lam_max_exact(p, rt, rw, theta)
        return ev[-1] > rel * np.max(np.abs(ev))
    if not pos(lo):
        return None
    if pos(hi):
        return hi
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if pos(mid):
            lo = mid
        else:
            hi = mid
    return lo

if __name__ == '__main__':
    import sys
    for rt in [0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99]:
        for rw in [0.0, 0.3, 0.6, 0.9]:
            for th in [0.0, 0.4, 0.8, 1.2, 1.5707963267948966]:
                print(f"rt={rt} rw={rw} th={th:.3f} p_H={threshold(rt, rw, th, tol=1e-5)}")
                sys.stdout.flush()
