"""Single-use coherent information of products N1 (x) N2 of qubit channels.

Q1(N) = max_rho [ S(N(rho)) - S(N^c(rho)) ]  (bits), maximised over input
density matrices rho on the 4-dim joint input of N1 (x) N2, parametrised as
rho = M M^dag / tr(M M^dag) with M a complex 4x4 matrix, BFGS from random starts
plus structured starts (maximally entangled with a reference is NOT needed:
coherent information is a function of the input density matrix alone).

Channels (Kraus form):
  dep(p):  rho -> (1-p) rho + p/3 (X rho X + Y rho Y + Z rho Z)
           antidegradable iff p >= 1/4; Q1 = 0 iff p >= ~0.18929; EB iff p >= 1/2.
  ampdamp(g): amplitude damping, antidegradable iff g >= 1/2.
  pauli(px, py, pz)
The test: if max_rho I_c(N1 (x) N2) > 0 with N2 antidegradable and Q1(N1) = 0,
then Q(N1 (x) N2) > 0, so EITHER Q(N1) > 0 OR (N1, N2) superactivates.
Numerical optimisation (float64, local search): a reported positive value is a
rigorous lower bound once the optimal rho is re-evaluated exactly (it is a
feasible point); a reported zero is only evidence.
Usage: python3 product_coherent_info.py
"""
import numpy as np
from scipy.optimize import minimize

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


def pauli(px, py, pz):
    return [np.sqrt(1 - px - py - pz) * I2, np.sqrt(px) * X, np.sqrt(py) * Y, np.sqrt(pz) * Z]


def dep(p):
    return pauli(p / 3, p / 3, p / 3)


def ampdamp(g):
    return [np.array([[1, 0], [0, np.sqrt(1 - g)]], dtype=complex),
            np.array([[0, np.sqrt(g)], [0, 0]], dtype=complex)]


def tensor_kraus(K1, K2):
    return [np.kron(a, b) for a in K1 for b in K2]


def entropy(r):
    w = np.linalg.eigvalsh((r + r.conj().T) / 2)
    w = w[w > 1e-15]
    return float(-(w * np.log2(w)).sum())


def coh_info(K, rho):
    # output: sum K rho K^dag ; complementary: E_ij = tr(K_i rho K_j^dag)
    out = sum(k @ rho @ k.conj().T for k in K)
    E = np.array([[np.trace(ki @ rho @ kj.conj().T) for kj in K] for ki in K])
    return entropy(out) - entropy(E)


def q1(K, d, restarts=30, seed=0, extra_starts=()):
    rng = np.random.default_rng(seed)

    def f(v):
        M = (v[:d * d] + 1j * v[d * d:]).reshape(d, d)
        r = M @ M.conj().T
        return -coh_info(K, r / np.trace(r).real)

    best = (-np.inf, None)
    starts = [rng.normal(size=2 * d * d) for _ in range(restarts)]
    for s in extra_starts:
        M = np.linalg.cholesky(s + 1e-9 * np.eye(d))
        starts.append(np.concatenate([M.real.ravel(), M.imag.ravel()]))
    for v0 in starts:
        res = minimize(f, v0, method="BFGS", options={"gtol": 1e-9, "maxiter": 2000})
        if -res.fun > best[0]:
            M = (res.x[:d * d] + 1j * res.x[d * d:]).reshape(d, d)
            r = M @ M.conj().T
            best = (-res.fun, r / np.trace(r).real)
    return best


if __name__ == "__main__":
    import sys
    print("sanity: Q1(dep 0.1) =", round(q1(dep(0.1), 2, 5)[0], 6),
          " (known 1-h(0.1)-0.1*log2(3) =",
          round(1 - (-(0.9 * np.log2(0.9) + 0.1 * np.log2(0.1))) - 0.1 * np.log2(3), 6), ")")
    print("sanity: Q1(ampdamp 0.3) =", round(q1(ampdamp(0.3), 2, 5)[0], 6))
    for p in (0.19, 0.20, 0.22, 0.24):
        print(f"Q1(dep {p}) = {q1(dep(p), 2, 10)[0]:.3e}")
