"""Float optimizer for Q1(N (x) E_{1/2,d}), N a qubit channel, E_{1/2,d} the 50% erasure
channel with input dimension d (= A_{1/2}^{(x) d} restricted to its single-excitation subspace).

For an input rho on A (x) A' (dim 2d), with N: A -> B and complementary N^c: A -> E,
  I_c(rho, N (x) E_{1/2,d}) = 1/2 [ S(B) - S(E) + S(BA') - S(EA') ]      (bits)
where all entropies are of (V (x) I) rho (V (x) I)^dag, V the Stinespring isometry of N.
Usage: python erasure_side_opt.py d p [restarts]
"""
import sys
import numpy as np
from scipy.optimize import minimize

LOG2 = np.log(2.0)
PAULI = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1.0, -1.0])]


def dep_kraus(p):
    w = [1 - p, p / 3, p / 3, p / 3]
    return [np.sqrt(x) * P for x, P in zip(w, PAULI)]


def stinespring(kraus):
    """V: A -> B (x) E as (dB*dE) x dA matrix, row index b*dE + e."""
    dB, dA = kraus[0].shape
    dE = len(kraus)
    V = np.zeros((dB * dE, dA), dtype=complex)
    for e, K in enumerate(kraus):
        for b in range(dB):
            V[b * dE + e, :] = K[b, :]
    return V


def ent_and_log(X):
    w, U = np.linalg.eigh((X + X.conj().T) / 2)
    w = np.clip(w, 1e-300, None)
    S = -np.sum(w * np.log(w)) / LOG2
    L = (U * np.log(w)) @ U.conj().T
    return S, L


def value_grad(rho, V, dB, dE, d):
    W = np.kron(V, np.eye(d))                       # rows (b,e,a'), cols (a,a')
    sig = W @ rho @ W.conj().T
    T = sig.reshape(dB, dE, d, dB, dE, d)
    mBA = np.einsum('ixjkxl->ijkl', T).reshape(dB * d, dB * d)
    mEA = np.einsum('xijxkl->ijkl', T).reshape(dE * d, dE * d)
    mB = np.einsum('ixyjxy->ij', T)
    mE = np.einsum('xiyxjy->ij', T)
    val, G = 0.0, np.zeros_like(sig)
    GT = G.reshape(dB, dE, d, dB, dE, d)
    for M, sgn, kind in [(mB, 1, 'B'), (mE, -1, 'E'), (mBA, 1, 'BA'), (mEA, -1, 'EA')]:
        S, L = ent_and_log(M)
        val += 0.5 * sgn * S
        c = -0.5 * sgn / LOG2
        if kind == 'B':
            GT += c * np.einsum('ij,xu,yv->ixyjuv', L, np.eye(dE), np.eye(d))
        elif kind == 'E':
            GT += c * np.einsum('ij,xu,yv->xiyujv', L, np.eye(dB), np.eye(d))
        elif kind == 'BA':
            L4 = L.reshape(dB, d, dB, d)
            GT += c * np.einsum('iajb,xu->ixaju b'.replace(' ', ''), L4, np.eye(dE))
        else:
            L4 = L.reshape(dE, d, dE, d)
            GT += c * np.einsum('iajb,xu->xiauj b'.replace(' ', ''), L4, np.eye(dB))
    Grho = W.conj().T @ G @ W
    return val, Grho


def optimize(kraus, d, restarts=6, seed=0, starts=()):
    V = stinespring(kraus)
    dB, dA = kraus[0].shape
    dE = len(kraus)
    n = dA * d
    rng = np.random.default_rng(seed)

    def f(x):
        M = (x[:n * n] + 1j * x[n * n:]).reshape(n, n)
        R = M @ M.conj().T
        t = np.real(np.trace(R))
        rho = R / t
        v, G = value_grad(rho, V, dB, dE, d)
        G = (G + G.conj().T) / 2
        Gm = 2 * (G - np.real(np.trace(G @ rho)) * np.eye(n)) @ M / t
        return -v, -np.concatenate([Gm.real.ravel(), Gm.imag.ravel()])

    best = (-np.inf, None)
    x0s = [np.concatenate([np.linalg.cholesky(r + 1e-9 * np.eye(n)).real.ravel(),
                           np.linalg.cholesky(r + 1e-9 * np.eye(n)).imag.ravel()]) for r in starts]
    x0s += [rng.normal(size=2 * n * n) for _ in range(restarts)]
    for x0 in x0s:
        r = minimize(f, x0, jac=True, method='L-BFGS-B', options={'maxiter': 5000, 'gtol': 1e-12, 'ftol': 1e-15})
        if -r.fun > best[0]:
            M = (r.x[:n * n] + 1j * r.x[n * n:]).reshape(n, n)
            R = M @ M.conj().T
            best = (-r.fun, R / np.real(np.trace(R)))
    return best


if __name__ == '__main__':
    d, p = int(sys.argv[1]), float(sys.argv[2])
    rs = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    v, rho = optimize(dep_kraus(p), d, restarts=rs)
    print(f"d={d} p={p}: Q1(D_p x E_1/2,d) >= {v:.6e}; eigs {np.round(np.linalg.eigvalsh(rho)[::-1], 4)}")
