"""Checks for the dual-rail reduction  Q(N (x) A_{1/2}) >= (1/m) Q(N (x) E_{1/2,m})  and the
Smith-Yard identity  I_c(N (x) E_{1/2,m}, rho_AC) = (I(X;B) - I(X;E))/2.
(1) Exact Stinespring identity: V^{(x)m} J = (J (x) J') V_erasure (numerically to 1e-15).
(2) Smith-Yard identity on random ensembles for random qubit channels (float).
(3) Noisy-preprocessing ensemble for D_p: rho_x = (1-q)|x><x| + q|1-x><1-x|, x in {0,1}, p_x = 1/2
    (sum of ranks m = 4), giving Q(D_p (x) A_1/2) >= (I(X;B)-I(X;E))/8; scan of the threshold in p.
python3 smith_yard_dualrail_check.py"""
import numpy as np
from itertools import product
from erasure_side_opt import value_grad, stinespring, dep_kraus

rng = np.random.default_rng(20261208)

def S(X):
    w = np.linalg.eigvalsh((X + X.conj().T) / 2); w = w[w > 1e-15]
    return float(-np.sum(w * np.log2(w)))

# (1) dual-rail identity
h = np.sqrt(0.5)
V1 = np.zeros((4, 2))           # rows b*2+f
V1[0 * 2 + 0, 0] = 1            # |0> -> |0>_B|0>_F
V1[1 * 2 + 0, 1] = h            # |1> -> h|1>_B|0>_F + h|0>_B|1>_F
V1[0 * 2 + 1, 1] = h
for m in (2, 3, 4):
    Vm = V1
    for _ in range(m - 1):
        Vm = np.kron(Vm, V1)    # rows (b1 f1 b2 f2 ...) ; reorder to (B..., F...)
    n = 2 ** m
    perm = np.zeros((4 ** m, 4 ** m))
    for bits in product(range(2), repeat=2 * m):
        src = int(''.join(map(str, bits)), 2)
        b = bits[0::2]; f = bits[1::2]
        dst = int(''.join(map(str, b + f)), 2)
        perm[dst, src] = 1
    Vm = perm @ Vm               # rows (B-string, F-string)
    J = np.zeros((n, m))
    for i in range(m):
        J[1 << (m - 1 - i), i] = 1
    vac = np.zeros(n); vac[0] = 1
    lhs = Vm @ J
    rhs = h * (np.kron(J, vac[:, None]) + np.kron(vac[:, None], J))
    print(f"(1) m={m}: ||V^m J - erasure isometry|| = {np.abs(lhs - rhs).max():.1e}")

# (2) Smith-Yard identity on random qubit channels
def rand_channel(r):
    G = rng.normal(size=(2 * r, 2)) + 1j * rng.normal(size=(2 * r, 2))
    Q, _ = np.linalg.qr(G)
    return [Q[2 * k:2 * k + 2, :] for k in range(r)]

def holevo_gap(kraus, ps, rhos):
    V = stinespring(kraus); dB, dE = 2, len(kraus)
    def outs(r):
        s = (V @ r @ V.conj().T).reshape(dB, dE, dB, dE)
        return np.einsum('ixjx->ij', s), np.einsum('xixj->ij', s)
    avgB = sum(p * outs(r)[0] for p, r in zip(ps, rhos)); avgE = sum(p * outs(r)[1] for p, r in zip(ps, rhos))
    IB = S(avgB) - sum(p * S(outs(r)[0]) for p, r in zip(ps, rhos))
    IE = S(avgE) - sum(p * S(outs(r)[1]) for p, r in zip(ps, rhos))
    return IB - IE

def sy_input(ps, rhos):
    """rho_AC = Tr_X |rho><rho|, |rho> = sum_x sqrt(p_x)|x>_X |rho_x>_AC, disjoint C-supports."""
    blocks = []
    off = 0
    m = sum(np.linalg.matrix_rank(r, tol=1e-12) for r in rhos)
    vecs = []
    for p, r in zip(ps, rhos):
        w, U = np.linalg.eigh(r)
        v = np.zeros((2, m), dtype=complex)
        for k in range(2):
            if w[k] > 1e-12:
                v[:, off] = np.sqrt(w[k]) * U[:, k]; off += 1
        vecs.append(np.sqrt(p) * v.reshape(2 * m))
    rho = sum(np.outer(v, v.conj()) for v in vecs)
    return rho, m

for t in range(5):
    kr = rand_channel(rng.integers(2, 5))
    k = 3
    ps = rng.dirichlet(np.ones(k))
    rhos = []
    for _ in range(k):
        M = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)); r = M @ M.conj().T; rhos.append(r / np.trace(r).real)
    rho, m = sy_input(ps, rhos)
    lhs = value_grad(rho, stinespring(kr), 2, len(kr), m)[0]
    print(f"(2) trial {t}: I_c(N x E_m) = {lhs:+.12f}   (I(X;B)-I(X;E))/2 = {holevo_gap(kr, ps, rhos)/2:+.12f}   m={m}")

# (3) noisy-preprocessing ensemble for the depolarizing channel
def gap_dep(p, q):
    r0 = np.diag([1 - q, q]); r1 = np.diag([q, 1 - q])
    return holevo_gap(dep_kraus(p), [0.5, 0.5], [r0, r1])
qs = np.linspace(0, 0.5, 2001)[:-1]
for p in (0.19, 0.20, 0.205, 0.21, 0.2110, 0.2115, 0.212, 0.215):
    g = max(gap_dep(p, q) for q in qs)
    print(f"(3) p={p:.4f}: max_q (I(X;B)-I(X;E)) = {g:+.3e}  => Q(D_p x A_1/2) >= {max(g,0)/8:.3e}")
