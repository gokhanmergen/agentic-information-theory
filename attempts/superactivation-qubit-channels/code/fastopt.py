"""Coherent-information maximisation with an analytic gradient (L-BFGS).
rho = M M^dag / t,  I_c = S(N(rho)) - S(N^c(rho))  (bits).
dI_c = tr(G d rho),  G = -N^dag(log2 sigma_B) + N_c^dag(log2 sigma_E),
N^dag(Y) = sum_k K_k^dag Y K_k,   N_c^dag(Y) = sum_ij Y_ji K_j^dag K_i,
grad_M = 2 (G - tr(G rho) I) M / t   (complex gradient; real/imag parts for L-BFGS).
Eigenvalues are floored at 1e-16 inside the logarithm only."""
import numpy as np
from scipy.optimize import minimize


def _logm2(S):
    w, V = np.linalg.eigh((S + S.conj().T) / 2)
    ent = -float(np.sum(np.where(w > 1e-300, w * np.log2(np.maximum(w, 1e-300)), 0.0)))
    L = (V * np.log2(np.maximum(w, 1e-16))) @ V.conj().T
    return ent, L


def make(K):
    K = np.array(K)                       # (n, dout, din)
    Kd = np.conj(np.transpose(K, (0, 2, 1)))
    KdK = np.einsum('jab,ibc->jiac', Kd, K)   # K_j^dag K_i  (n, n, din, din)

    def f(rho):
        B = np.einsum('kab,bc,kdc->ad', K, rho, K.conj())
        E = np.einsum('iab,bc,jac->ij', K, rho, K.conj())
        sB, LB = _logm2(B)
        sE, LE = _logm2(E)
        G = -np.einsum('kba,bc,kcd->ad', K.conj(), LB, K) + np.einsum('ji,jiac->ac', LE, KdK)
        return sB - sE, G
    return f


def maximise(K, d, starts, iters=3000):
    f = make(K)

    def obj(v):
        M = (v[:d * d] + 1j * v[d * d:]).reshape(d, d)
        R = M @ M.conj().T
        t = np.trace(R).real
        rho = R / t
        val, G = f(rho)
        Gp = (G - np.trace(G @ rho).real * np.eye(d)) / t
        g = 2 * Gp @ M
        return -val, -np.concatenate([g.real.ravel(), g.imag.ravel()])

    best = (-np.inf, None)
    for s in starts:
        if isinstance(s, np.ndarray) and s.ndim == 2:
            w, V = np.linalg.eigh(s); M0 = V @ np.diag(np.sqrt(np.clip(w, 0, None) + 1e-10))
            v0 = np.concatenate([M0.real.ravel(), M0.imag.ravel()])
        else:
            v0 = s
        r = minimize(obj, v0, jac=True, method="L-BFGS-B", options={"maxiter": iters, "ftol": 1e-15, "gtol": 1e-11})
        if -r.fun > best[0]:
            M = (r.x[:d * d] + 1j * r.x[d * d:]).reshape(d, d); R = M @ M.conj().T
            best = (-r.fun, R / np.trace(R).real)
    return best
