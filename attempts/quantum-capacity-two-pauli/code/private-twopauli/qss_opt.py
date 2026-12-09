# Symmetric-side-channel quantity  F(rho_RA) = I(R;B) - I(R;E)  for the two-Pauli channel T_p.
# Q_ss(T_p) = (1/2) sup F  (Smith-Smolin-Winter).  Usage: python3 qss_opt.py dR rank p1 p2 ...
import numpy as np, sys
from scipy.optimize import minimize

I2 = np.eye(2); X = np.array([[0, 1], [1, 0]], complex); Z = np.diag([1, -1]).astype(complex)


def kraus(p):
    return [np.sqrt(1 - p) * I2, np.sqrt(p / 2) * X, np.sqrt(p / 2) * Z]


def iso(p, K=None):
    """Stinespring V: A -> B (x) E as a (2*dE) x 2 matrix (B index major)."""
    K = K or kraus(p)
    dE = len(K)
    V = np.zeros((2, dE, 2), complex)
    for e, k in enumerate(K):
        V[:, e, :] = k
    return V.reshape(2 * dE, 2)


def ent_log(s):
    w, U = np.linalg.eigh(s)
    w = np.clip(w, 1e-300, None)
    return -(w * np.log2(w)).sum(), (U * np.log2(w)) @ U.conj().T


def F_and_grad(rho, dR, V):
    dE = V.shape[0] // 2
    W = np.kron(np.eye(dR), V)
    Om = W @ rho @ W.conj().T
    T = Om.reshape(dR, 2, dE, dR, 2, dE)
    RB = np.einsum('abeABe->abAB', T).reshape(2 * dR, 2 * dR)
    RE = np.einsum('abeAbE->aeAE', T).reshape(dE * dR, dE * dR)
    B = np.einsum('abeaBe->bB', T)
    E = np.einsum('abeabE->eE', T)
    val = 0.0
    G = np.zeros((dR, 2, dE, dR, 2, dE), complex)
    IR, IB, IE = np.eye(dR), np.eye(2), np.eye(dE)
    for M, sgn, kind in [(B, 1, 'B'), (RB, -1, 'RB'), (E, -1, 'E'), (RE, 1, 'RE')]:
        S, L = ent_log(M)
        val += sgn * S
        L = -L  # dS = tr(-log2 M dM)  (trace-preserving part drops out)
        if kind == 'B':
            Lf = np.einsum('bB,aA,eE->abeABE', L, IR, IE)
        elif kind == 'E':
            Lf = np.einsum('eE,aA,bB->abeABE', L, IR, IB)
        elif kind == 'RB':
            Lf = np.einsum('abAB,eE->abeABE', L.reshape(dR, 2, dR, 2), IE)
        else:
            Lf = np.einsum('aeAE,bB->abeABE', L.reshape(dR, dE, dR, dE), IB)
        G += sgn * Lf
    G = G.reshape(2 * dE * dR, 2 * dE * dR)
    return val, W.conj().T @ G @ W


def unpack(x, dR, r):
    n = 2 * dR
    M = (x[:n * r] + 1j * x[n * r:]).reshape(n, r)
    t = np.real(np.trace(M @ M.conj().T))
    return M, t


def obj(x, dR, r, V):
    M, t = unpack(x, dR, r)
    rho = M @ M.conj().T / t
    f, g = F_and_grad(rho, dR, V)
    gm = 2 * (g @ M) / t - 2 * np.real(np.trace(g @ rho)) * M / t
    return -f, -np.concatenate([gm.real.ravel(), gm.imag.ravel()])


def best(p, dR, r, trials=30, seed=1, x0s=None, V=None):
    V = iso(p) if V is None else V
    rng = np.random.default_rng(seed)
    b, bx = -np.inf, None
    starts = list(x0s or []) + [rng.normal(size=2 * 2 * dR * r) for _ in range(trials)]
    for x0 in starts:
        res = minimize(obj, x0, args=(dR, r, V), jac=True, method='L-BFGS-B',
                       options={'maxiter': 5000, 'gtol': 1e-13, 'ftol': 1e-16})
        if -res.fun > b:
            b, bx = -res.fun, res.x
    return b, bx


if __name__ == "__main__":
    dR = int(sys.argv[1]); r = int(sys.argv[2])
    for p in [float(a) for a in sys.argv[3:]]:
        b, bx = best(p, dR, r)
        print(p, dR, r, b, flush=True)
