"""Local maximization of the Smith-Smolin-Winter (SSW) Lemma-1 integrand for the qubit
depolarizing channel D_p:

    f(rho_{A At F}) = I(A;B|F) - I(A;E|F) = S(BF) - S(ABF) - S(EF) + S(AEF),

with (B,E) the output/environment of D_p's Stinespring isometry on At.  SSW (IEEE TIT 54,
4208 (2008), Lemma 1 and Theorem 2) give Q_ss(D_p) = sup f/2.  Here rho = M M^dag / tr with
M a complex (dA*2*dF) x r matrix.  Float64, L-BFGS with finite-difference gradients:
the values are lower bounds found by a LOCAL optimizer, nothing more.

Usage: python3 qss_lemma1_opt.py dA dF r p1 [p2 ...]     (needs numpy, scipy)
"""
import sys
import numpy as np
from scipy.optimize import minimize

X = np.array([[0, 1], [1, 0]], complex)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1]).astype(complex)
I2 = np.eye(2)


def kraus_dep(p):
    return [np.sqrt(1 - p) * I2] + [np.sqrt(p / 3) * P for P in (X, Y, Z)]


def S(rho):
    w = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
    w = w[w > 1e-15]
    return float(-(w * np.log2(w)).sum())


def ptrace(rho, dims, keep):
    n = len(dims)
    rho = rho.reshape(dims + dims)
    for i in sorted([i for i in range(n) if i not in keep], reverse=True):
        m = rho.ndim // 2
        rho = np.trace(rho, axis1=i, axis2=i + m)
    d = int(np.prod([dims[i] for i in keep]))
    return rho.reshape(d, d)


def isometry(K):
    nE = len(K)
    V = np.zeros((2 * nE, 2), complex)  # B (x) E ordering
    for e, k in enumerate(K):
        for b in range(2):
            V[b * nE + e, :] = k[b, :]
    return V


def f_val(rho, K, dA, dF):
    V = isometry(K)
    nE = len(K)
    W = np.kron(np.kron(np.eye(dA), V), np.eye(dF))
    om = W @ rho @ W.conj().T
    dims = [dA, 2, nE, dF]  # A B E F
    return (S(ptrace(om, dims, [1, 3])) - S(ptrace(om, dims, [0, 1, 3]))
            - S(ptrace(om, dims, [2, 3])) + S(ptrace(om, dims, [0, 2, 3])))


def run(p, dA, dF, r, seed, x0=None, iters=3000):
    K = kraus_dep(p)
    n = dA * 2 * dF
    rng = np.random.default_rng(seed)

    def unpack(x):
        M = (x[:n * r] + 1j * x[n * r:]).reshape(n, r)
        R = M @ M.conj().T
        return R / np.trace(R).real

    def obj(x):
        return -f_val(unpack(x), K, dA, dF)

    if x0 is None:
        x0 = rng.normal(size=2 * n * r)
    res = minimize(obj, x0, method="L-BFGS-B", options={"maxiter": iters, "maxfun": 10**7})
    return -res.fun, res.x


if __name__ == "__main__":
    dA, dF, r = map(int, sys.argv[1:4])
    ps = [float(s) for s in sys.argv[4:]]
    x = None
    for p in ps:
        best, bx = -1.0, None
        for s in range(4 if x is None else 2):
            v, xx = run(p, dA, dF, r, s, x0=(x if (x is not None and s == 0) else None))
            if v > best:
                best, bx = v, xx
        x = bx
        print(f"p={p:.4f} dA={dA} dF={dF} r={r} max f/2 = {best / 2:.3e}", flush=True)
