"""Coherent information of rank-two symmetric-subspace inputs through N_p^{(x)n},
N_p(rho) = (1-p) rho + (p/2)(X rho X + Z rho Z)   (repo / DiVincenzo-Shor-Smolin parametrization;
the "2-Pauli channel with parameter q" of arXiv:2508.09978 Sec 5.1.1 is the same, while
arXiv:2605.09138 uses q = p/2, i.e. Pauli weights (1-2q, q, 0, q)).

Input:  rho = sum_i |psi_i><psi_i|, psi_i in Sym^n(C^2) given by Dicke coefficients
        (psi_i[s] = coefficient of the normalized Dicke state with s ones), sum_i ||psi_i||^2 = 1.
Purification |Psi> = sum_i |i>_R |psi_i>,  I_c = S(B) - S(RB).

Schur-Weyl: M^{(x)n} = (+)_k [det(M)^k Sym^{n-2k}(M)] (x) 1_{d_k},  d_k = C(n,k) - C(n,k-1).
For X = (|phi><phi'|)^{(x)n}, N^{(x)n}(X) = N(|phi><phi'|)^{(x)n}; polarizing in phi, phi'
gives the linear map L_k : End(Sym^n) -> End(Sym^{n-2k}),
  L_k[r,c,s,t] = coeff_{e1^r y^s b^t}( det^k A^{m-c} B^c ) * sqrt(C(m,c)/C(m,r)) / sqrt(C(n,s)C(n,t)),
with phi = (1,y), conj(phi') = (1,b), M = N(|phi><phi'|) = [[alpha,beta],[gamma,delta]],
A = alpha + gamma e1, B = beta + delta e1 (Sym^m acts by e0 -> M e0, e1 -> M e1).

All polynomial coefficients of A and B are >= 0 for p <= 2/3, so the Sym^m part has no
cancellation; det has mixed signs (checked against exact rational arithmetic in tests).
"""
import numpy as np
from math import comb


def channel_polys(p):
    """Coefficient arrays A[r,s,t], B[r,s,t] (r = e1 power, s = y power, t = b power) and det[s,t]."""
    A = np.zeros((2, 2, 2)); B = np.zeros((2, 2, 2))
    A[0, 0, 0] = 1 - p / 2; A[0, 1, 1] = p / 2          # alpha = M00
    A[1, 1, 0] = 1 - 1.5 * p; A[1, 0, 1] = p / 2        # gamma = M10
    B[0, 0, 1] = 1 - 1.5 * p; B[0, 1, 0] = p / 2        # beta  = M01
    B[1, 1, 1] = 1 - p / 2; B[1, 0, 0] = p / 2          # delta = M11
    c1 = (p / 2) * (1 - p / 2); c2 = (p / 2) * (1 - 1.5 * p); c3 = 2 * p * (1 - p)
    D = np.zeros((3, 3))
    D[0, 0] = c1; D[2, 2] = c1; D[0, 2] = -c2; D[2, 0] = -c2; D[1, 1] = c3
    return A, B, D


def _mul3(P, Q):
    """Product of two polys given as sparse small arrays Q (shape 2x2x2) times dense P."""
    r, s, t = P.shape
    out = np.zeros((r + 1, s + 1, t + 1), dtype=P.dtype)
    for (i, j, l), v in np.ndenumerate(Q):
        if v != 0:
            out[i:i + r, j:j + s, l:l + t] += v * P
    return out


def build_L(n, p, dtype=float):
    """Return list over k of (d_k, L_k) with L_k of shape (m+1, m+1, n+1, n+1), m = n-2k."""
    A, B, D = channel_polys(p)
    if dtype is not float:
        A = A.astype(dtype); B = B.astype(dtype); D = D.astype(dtype)
    # rows[c] = A^{m-c} B^c as array (m+1, m+1, m+1), iterate m = 0..n
    row = [np.ones((1, 1, 1), dtype=A.dtype)]
    out = {}
    for m in range(0, n + 1):
        if m > 0:
            new = [_mul3(row[0], A)]
            for c in range(1, m + 1):
                if c < m:
                    new.append(_mul3(row[c], A))  # A^{m-c} B^c from A^{m-1-c}B^c
                else:
                    new.append(_mul3(row[c - 1], B))
            row = new
        if (n - m) % 2 == 0:
            k = (n - m) // 2
            # stack: P[r, c, s, t]
            P = np.stack(row, axis=1)  # (m+1 r, m+1 c, m+1 s, m+1 t)
            for _ in range(k):  # multiply by det (in s,t)
                a, b_, s, t = P.shape
                Q = np.zeros((a, b_, s + 2, t + 2), dtype=P.dtype)
                for (i, j), v in np.ndenumerate(D):
                    if v != 0:
                        Q[:, :, i:i + s, j:j + t] += v * P
                P = Q
            assert P.shape[2] == n + 1
            out[k] = P
    res = []
    cn = np.array([comb(n, s) for s in range(n + 1)], dtype=float)
    for k in range(0, n // 2 + 1):
        m = n - 2 * k
        P = out[k]
        cm = np.array([comb(m, r) for r in range(m + 1)], dtype=float)
        scale = (np.sqrt(cm)[None, :] / np.sqrt(cm)[:, None])[:, :, None, None] / \
                np.sqrt(np.outer(cn, cn))[None, None, :, :]
        if dtype is float:
            L = P * scale
        else:
            L = P * scale.astype(dtype)
        dk = comb(n, k) - (comb(n, k - 1) if k > 0 else 0)
        res.append((dk, L))
    return res


def _eta_and_grad(H):
    """-Tr H log2 H for Hermitian PSD H (unnormalized); returns value and G = -(log2 H + 1/ln2)."""
    w, V = np.linalg.eigh(H)
    w = np.clip(w, 0, None)
    pos = w > 1e-300
    lw = np.zeros_like(w); lw[pos] = np.log2(w[pos])
    val = -np.sum(w * lw)
    lw_g = np.where(pos, lw, np.log2(1e-300))
    G = -(V * (lw_g + 1 / np.log(2))) @ V.conj().T
    return val, G


def coh_info(Ls, psi, grad=False):
    """psi: complex array (2, n+1), sum of squared norms = 1. Returns I_c (bits), optionally dI/d conj(psi)."""
    SB = 0.0; SRB = 0.0
    n1 = psi.shape[1]
    gpsi = np.zeros_like(psi) if grad else None
    # outer products psi_i (x) conj(psi_j), flattened over (s,t)
    O = np.einsum('is,jt->ijst', psi, psi.conj()).reshape(4, n1 * n1)
    for dk, L in Ls:
        m1 = L.shape[0]
        W = L.reshape(m1 * m1, n1 * n1)
        Bij = (O @ W.T).reshape(2, 2, m1, m1)
        Bl = Bij[0, 0] + Bij[1, 1]
        RB = np.block([[Bij[0, 0], Bij[0, 1]], [Bij[1, 0], Bij[1, 1]]])
        Bl = (Bl + Bl.conj().T) / 2; RB = (RB + RB.conj().T) / 2
        vB, GB = _eta_and_grad(Bl)
        vRB, GRB = _eta_and_grad(RB)
        SB += dk * vB; SRB += dk * vRB
        if grad:
            # Tr(G L[:,:,s,t]) = sum_{rc} G[c,r] L[r,c,s,t]
            Gs = [GB.T]
            for i in range(2):
                for j in range(2):
                    Gs.append(GRB[j * m1:(j + 1) * m1, i * m1:(i + 1) * m1].T)
            T = (np.stack(Gs).reshape(5, m1 * m1) @ W).reshape(5, n1, n1)
            # dS(B)/d conj(psi_j[t]) = dk sum_s psi_j[s] T_B[s,t]
            gpsi += dk * (psi @ T[0])
            for i in range(2):
                for j in range(2):
                    gpsi[j] -= dk * (psi[i] @ T[1 + 2 * i + j])
    Ic = SB - SRB
    return (Ic, gpsi) if grad else Ic


def total_trace(Ls, psi):
    tot = 0.0
    for dk, L in Ls:
        B = np.einsum('is,rcst,it->rc', psi, L, psi.conj())
        tot += dk * np.trace(B).real
    return tot
