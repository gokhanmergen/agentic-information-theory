"""SDP test of Zhu-Wang 'complete observable shadowing' (arXiv:2607.24693) for small channels.

Reformulation (sketch, see attempt file): N^c completely shadows N iff there exist a
Hermiticity-preserving linear J : L(B) -> L(E) with N^{c dagger}(J(Y)) = N^dagger(Y)  (unbiasedness)
and a contraction T on B (x) E with  T (Y (x) 1_E) V = (1_B (x) J(Y)) V  for all Y,
where V = sum_i K_i (x) |i> : A -> B (x) E is the Stinespring isometry.
We minimise t = ||T||_op; shadowing holds iff t* <= 1.
"""
import sys
import numpy as np
import cvxpy as cp

X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
I2 = np.eye(2, dtype=complex)


def stinespring(kraus):
    dE = len(kraus)
    dB, dA = kraus[0].shape
    V = np.zeros((dB * dE, dA), dtype=complex)
    for i, K in enumerate(kraus):
        e = np.zeros((dE, 1)); e[i, 0] = 1
        V += np.kron(K, e)
    assert np.allclose(V.conj().T @ V, np.eye(dA)), "not trace preserving"
    return V, dA, dB, dE


def shadow_norm(kraus, solver=None):
    V, dA, dB, dE = stinespring(kraus)
    n = dB * dE
    # J_{bb'} = J(|b><b'|)
    J = {}
    cons = []
    for b in range(dB):
        for bp in range(dB):
            J[(b, bp)] = cp.Variable((dE, dE), complex=True)
    for b in range(dB):
        for bp in range(b, dB):
            if b == bp:
                cons.append(J[(b, b)] == J[(b, b)].H)
            else:
                cons.append(J[(bp, b)] == J[(b, bp)].H)
    T = cp.Variable((n, n), complex=True)
    t = cp.Variable()
    IB = np.eye(dB); IE = np.eye(dE)
    for b in range(dB):
        for bp in range(dB):
            Ebb = np.zeros((dB, dB)); Ebb[b, bp] = 1
            lhs_unb = V.conj().T @ cp.kron(IB, J[(b, bp)]) @ V
            rhs_unb = V.conj().T @ np.kron(Ebb, IE) @ V
            cons.append(lhs_unb == rhs_unb)
            cons.append(T @ (np.kron(Ebb, IE) @ V) == cp.kron(IB, J[(b, bp)]) @ V)
    M = cp.bmat([[t * np.eye(n), T.H], [T, t * np.eye(n)]])
    cons.append(M >> 0)
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=solver)
    return prob.value, prob.status


def depolarizing(p):
    # D_p(rho) = (1-p) rho + p/3 (X rho X + Y rho Y + Z rho Z)
    return [np.sqrt(1 - p) * I2, np.sqrt(p / 3) * X, np.sqrt(p / 3) * Y, np.sqrt(p / 3) * Z]


def two_pauli(p):
    return [np.sqrt(1 - p) * I2, np.sqrt(p / 2) * X, np.sqrt(p / 2) * Z]


def noisy_werner_holevo(x, d=3):
    # Lambda_x(X) = (1-x) X + x (Tr X * 1 - X^T)/(d-1).  Kraus of the WH part: (|j><k| - |k><j|)/sqrt(d-1), j<k
    ks = [np.sqrt(1 - x) * np.eye(d, dtype=complex)]
    for j in range(d):
        for k in range(j + 1, d):
            A = np.zeros((d, d), dtype=complex); A[j, k] = 1; A[k, j] = -1
            ks.append(np.sqrt(x / (d - 1)) * A)
    return ks


def check_tp(kraus):
    s = sum(K.conj().T @ K for K in kraus)
    return np.allclose(s, np.eye(s.shape[0]))


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("wh", "all"):
        for x in [0.3, 0.4, 0.5, 0.6, 2 / 3, 0.8]:
            ks = noisy_werner_holevo(x)
            assert check_tp(ks)
            print("WH3 x=%.4f  t*=%.6f" % (x, shadow_norm(ks)[0]), flush=True)
    if which in ("depol", "all"):
        for p in [0.10, 0.15, 0.19, 0.20, 0.22, 0.24, 0.245, 0.25, 0.26, 0.30]:
            print("depol p=%.4f  t*=%.6f" % (p, shadow_norm(depolarizing(p))[0]), flush=True)
    if which in ("twopauli", "all"):
        for p in [0.15, 0.2273, 0.25, 0.28, 0.30, 0.32, 1 / 3, 0.35]:
            print("2pauli p=%.4f  t*=%.6f" % (p, shadow_norm(two_pauli(p))[0]), flush=True)
