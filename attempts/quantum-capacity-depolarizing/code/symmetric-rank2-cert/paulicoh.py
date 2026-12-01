"""Coherent information of rank-two symmetric-subspace inputs through a qubit Pauli channel, n copies.

Adapted from attempts/quantum-capacity-two-pauli/code/symmetric-rank2/symcoh.py; the only change is that the
channel is a general Pauli channel N(A) = wI A + wX XAX + wY YAY + wZ ZAZ.  The default use here is the
depolarizing channel in the repository parametrization
    D_p(rho) = (1-p) rho + (p/3)(X rho X + Y rho Y + Z rho Z),     weights (1-p, p/3, p/3, p/3).
(arXiv:2605.09138 and arXiv:2608.15870 quote the per-Pauli weight p/3; multiply their numbers by 3.)

Input:  rho = sum_i |psi_i><psi_i|, psi_i in Sym^n(C^2) as Dicke coefficients (shape (2, n+1)), sum ||psi_i||^2 = 1.
Purification |Psi> = sum_i |i>_R |psi_i>,  I_c = S(B) - S(RB).

Schur-Weyl: M^{(x)n} = (+)_k [det(M)^k Sym^{n-2k}(M)] (x) 1_{d_k},  d_k = C(n,k) - C(n,k-1), m = n-2k.
With phi = (1,y), conj(phi') = (1,b), A := |phi><phi'| = [[1, b], [y, yb]] and M = N(A):
    M00 = (wI+wZ) + (wX+wY) yb      M01 = (wI-wZ) b + (wX-wY) y
    M10 = (wI-wZ) y + (wX-wY) b      M11 = (wX+wY) + (wI+wZ) yb
(using XAX = [[A11,A10],[A01,A00]], YAY = [[A11,-A10],[-A01,A00]], ZAZ = [[A00,-A01],[-A10,A11]]).
Block k of N^{(x)n}(|D_s><D_t|) is
    L_k[r,c,s,t] = [e1^r y^s b^t] det(M)^k (M00 + M10 e1)^{m-c} (M01 + M11 e1)^c * sqrt(C(m,c)/C(m,r)) / sqrt(C(n,s)C(n,t)).
For the depolarizing channel det(M) = (2p/3)(1-2p/3)(1+yb)^2 and every polynomial coefficient is >= 0 for p <= 3/4.
"""
import numpy as np
from math import comb


def depol_weights(p):
    return (1 - p, p / 3, p / 3, p / 3)


def channel_polys(w):
    """Coefficient arrays A[r,s,t] (= M00 + M10 e1), B[r,s,t] (= M01 + M11 e1), r = e1 power, s = y power,
    t = b power, and det[s,t].  w = (wI, wX, wY, wZ); entries may be floats, Fractions or ints."""
    wI, wX, wY, wZ = w
    P, Q, R, T = wI + wZ, wX + wY, wI - wZ, wX - wY
    zero = 0 * wI
    A = np.full((2, 2, 2), zero, dtype=object); B = np.full((2, 2, 2), zero, dtype=object)
    A[0, 0, 0] = P; A[0, 1, 1] = Q            # M00 = P + Q yb
    A[1, 1, 0] = R; A[1, 0, 1] = T            # M10 = R y + T b
    B[0, 0, 1] = R; B[0, 1, 0] = T            # M01 = R b + T y
    B[1, 1, 1] = P; B[1, 0, 0] = Q            # M11 = Q + P yb
    # det = M00 M11 - M01 M10 as a polynomial in (y, b)
    D = np.full((3, 3), zero, dtype=object)
    D[0, 0] += P * Q; D[1, 1] += P * P + Q * Q; D[2, 2] += Q * P       # (P + Q yb)(Q + P yb)
    D[1, 1] -= R * R + T * T; D[0, 2] -= R * T; D[2, 0] -= T * R       # (R b + T y)(R y + T b)
    return A, B, D


def _mul3(P, Q):
    r, s, t = P.shape
    out = np.zeros((r + 1, s + 1, t + 1), dtype=P.dtype)
    for (i, j, l), v in np.ndenumerate(Q):
        if v != 0:
            out[i:i + r, j:j + s, l:l + t] += v * P
    return out


def build_L(n, w):
    """List over k of (d_k, L_k), L_k of shape (m+1, m+1, n+1, n+1), m = n-2k.  w: Pauli weights or a float p
    (interpreted as the depolarizing parameter)."""
    if np.isscalar(w):
        w = depol_weights(float(w))
    A, B, D = (x.astype(float) for x in channel_polys(tuple(float(v) for v in w)))
    row = [np.ones((1, 1, 1))]
    out = {}
    for m in range(0, n + 1):
        if m > 0:
            row = [_mul3(row[c], A) if c < m else _mul3(row[c - 1], B) for c in range(m + 1)]
        if (n - m) % 2 == 0:
            k = (n - m) // 2
            P = np.stack(row, axis=1)
            for _ in range(k):
                a, b_, s, t = P.shape
                Qm = np.zeros((a, b_, s + 2, t + 2))
                for (i, j), v in np.ndenumerate(D):
                    if v != 0:
                        Qm[:, :, i:i + s, j:j + t] += v * P
                P = Qm
            out[k] = P
    res = []
    cn = np.array([comb(n, s) for s in range(n + 1)], dtype=float)
    for k in range(0, n // 2 + 1):
        m = n - 2 * k
        cm = np.array([comb(m, r) for r in range(m + 1)], dtype=float)
        scale = (np.sqrt(cm)[None, :] / np.sqrt(cm)[:, None])[:, :, None, None] / np.sqrt(np.outer(cn, cn))[None, None]
        dk = comb(n, k) - (comb(n, k - 1) if k > 0 else 0)
        res.append((dk, out[k] * scale))
    return res


def _eta_and_grad(H):
    w, V = np.linalg.eigh(H)
    w = np.clip(w, 0, None)
    pos = w > 1e-300
    lw = np.zeros_like(w); lw[pos] = np.log2(w[pos])
    val = -np.sum(w * lw)
    lw_g = np.where(pos, lw, np.log2(1e-300))
    G = -(V * (lw_g + 1 / np.log(2))) @ V.conj().T
    return val, G


def coh_info(Ls, psi, grad=False):
    """psi: complex (2, n+1), unit norm.  Returns I_c in bits (and dI/d conj(psi) if grad)."""
    SB = 0.0; SRB = 0.0
    n1 = psi.shape[1]
    gpsi = np.zeros_like(psi) if grad else None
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
            Gs = [GB.T]
            for i in range(2):
                for j in range(2):
                    Gs.append(GRB[j * m1:(j + 1) * m1, i * m1:(i + 1) * m1].T)
            T = (np.stack(Gs).reshape(5, m1 * m1) @ W).reshape(5, n1, n1)
            gpsi += dk * (psi @ T[0])
            for i in range(2):
                for j in range(2):
                    gpsi[j] -= dk * (psi[i] @ T[1 + 2 * i + j])
    Ic = SB - SRB
    return (Ic, gpsi) if grad else Ic


def total_trace(Ls, psi):
    return sum(dk * np.trace(np.einsum('is,rcst,it->rc', psi, L, psi.conj())).real for dk, L in Ls)


def load_pt(path):
    """Read a PyTorch-saved complex tensor (Agarwal et al. state files) without torch: returns ndarray."""
    import zipfile, pickle
    zf = zipfile.ZipFile(path)
    names = zf.namelist()
    pkl = [x for x in names if x.endswith('data.pkl')][0]
    root = pkl[:-len('data.pkl')]
    dtypes = {'ComplexDoubleStorage': np.complex128, 'DoubleStorage': np.float64,
              'ComplexFloatStorage': np.complex64, 'FloatStorage': np.float32}

    class Stor:
        def __init__(self, kind, key): self.kind, self.key = kind, key

    def rebuild(storage, offset, size, stride, *rest):
        raw = np.frombuffer(zf.read(root + 'data/' + storage.key), dtype=dtypes[storage.kind])
        return np.lib.stride_tricks.as_strided(raw[offset:], shape=size,
                                               strides=[s * raw.itemsize for s in stride]).copy()

    class U(pickle.Unpickler):
        def find_class(self, mod, name):
            if name == '_rebuild_tensor_v2': return rebuild
            if name in dtypes: return name
            if mod == 'collections' and name == 'OrderedDict':
                import collections; return collections.OrderedDict
            if mod == 'torch' and name == 'device': return lambda *a: None
            raise pickle.UnpicklingError(f'unexpected {mod}.{name}')

        def persistent_load(self, pid):
            return Stor(pid[1], pid[2])

    return U(zf.open(pkl)).load()


def coh_info_stream(n, w, psi):
    """Same value as coh_info(build_L(n, w), psi) but builds one Schur block at a time and contracts it with psi
    immediately (memory O(n^4) instead of the full list of L_k).  No gradient."""
    if np.isscalar(w):
        w = depol_weights(float(w))
    A, B, D = (x.astype(float) for x in channel_polys(tuple(float(v) for v in w)))
    cn = np.sqrt(np.array([comb(n, s) for s in range(n + 1)], dtype=float))
    u = psi / cn[None, :]                       # psi_i[s] / sqrt(C(n,s))
    SB = SRB = 0.0
    row = [np.ones((1, 1, 1))]
    for m in range(0, n + 1):
        if m > 0:
            row = [_mul3(row[c], A) if c < m else _mul3(row[c - 1], B) for c in range(m + 1)]
        if (n - m) % 2:
            continue
        k = (n - m) // 2
        # det^k as a (2k+1)x(2k+1) polynomial in (y, b)
        Dk = np.ones((1, 1))
        for _ in range(k):
            s_, t_ = Dk.shape; Q = np.zeros((s_ + 2, t_ + 2))
            for (i, j), v in np.ndenumerate(D):
                if v != 0:
                    Q[i:i + s_, j:j + t_] += v * Dk
            Dk = Q
        # contract psi with det^k first: W_ij[s', t'] = sum_{sig,tau} Dk[sig,tau] u_i[s'+sig] conj(u_j[t'+tau])
        m1 = m + 1
        Wij = np.zeros((2, 2, m1, m1), complex)
        for (sg, ta), v in np.ndenumerate(Dk):
            if v != 0:
                Wij += v * np.einsum('is,jt->ijst', u[:, sg:sg + m1], u[:, ta:ta + m1].conj())
        P = np.stack(row, axis=1).reshape(m1 * m1, m1 * m1)      # [r,c] x [s',t']
        Bij = (Wij.reshape(4, m1 * m1) @ P.T).reshape(2, 2, m1, m1)
        cm = np.sqrt(np.array([comb(m, r) for r in range(m1)], dtype=float))
        Bij = Bij * (cm[None, :] / cm[:, None])[None, None]
        dk = comb(n, k) - (comb(n, k - 1) if k > 0 else 0)
        Bl = Bij[0, 0] + Bij[1, 1]
        RB = np.block([[Bij[0, 0], Bij[0, 1]], [Bij[1, 0], Bij[1, 1]]])
        SB += dk * _eta_and_grad((Bl + Bl.conj().T) / 2)[0]
        SRB += dk * _eta_and_grad((RB + RB.conj().T) / 2)[0]
    return SB - SRB
