#!/usr/bin/env python3
"""
Numerical verification for Part 1 (Matrix-SNR Single-Crossing Inequality).

Verifies for non-Gaussian finite-support random vectors X in R^d (d = 2, 3)
with non-commuting S_0, S_1, J (including singular S_0, singular D, and
rank-deficient/degenerate X where E_X(S) is non-invertible):

1. Gram invariance: E_X(H) depends only on S = H^T H.
2. Exact directional derivative identity:
       -(d/dt) E_X(S_0 + t D) = E[Cov(X | Y_t) D Cov(X | Y_t)].
3. Matrix variance inequality:
       E[Cov(X | Y_t) D Cov(X | Y_t)] >= E_X(S(t)) D E_X(S(t))  (Loewner).
4. Effective Fisher monotonicity (full-rank X):
       K_X(S_1) - K_X(S_0) >= 0,  K_X(S) = E_X(S)^{-1} - S.
5. Singularity-free congruence Riccati monotonicity (all X, incl. singular):
       R(1) - R(0) >= 0,  R(t) = (J + S(t)) - (J + S(t)) E_X(S(t)) (J + S(t)).
6. Tight single-crossing implication:
       E_X(S_0) <= (J + S_0)^{-1}  ==>  E_X(S_1) <= (J + S_1)^{-1}.
"""

import numpy as np
from scipy.special import roots_hermite


def sym_sqrt(S: np.ndarray) -> np.ndarray:
    vals, vecs = np.linalg.eigh(0.5 * (S + S.T))
    return vecs @ np.diag(np.sqrt(np.maximum(vals, 0.0))) @ vecs.T


def mmse_and_deriv_gh(P: np.ndarray, xs: np.ndarray, H: np.ndarray, D: np.ndarray, n_gh: int = 20):
    """
    Exact numerical evaluation of E_X(H) and E[Cov(X|Y) D Cov(X|Y)] via tensor
    Gauss-Hermite quadrature over Z ~ N(0, I_d) conditioned on each atom x_i.
    """
    d = xs.shape[1]
    t, w = roots_hermite(n_gh)
    z1d = np.sqrt(2.0) * t
    w1d = w / np.sqrt(np.pi)

    grids = np.meshgrid(*([z1d] * d), indexing="ij")
    Z = np.stack([g.ravel() for g in grids], axis=1)  # (M, d)
    W = w1d
    for _ in range(d - 1):
        W = np.outer(W, w1d).ravel()

    HX = xs @ H.T  # (k, d)
    xs_outer = xs[:, :, None] * xs[:, None, :]  # (k, d, d)
    logP = np.log(P)

    E = np.zeros((d, d))
    E_ADA = np.zeros((d, d))
    for i in range(len(P)):
        Y = HX[i][None, :] + Z  # (M, d)
        diff = Y[:, None, :] - HX[None, :, :]  # (M, k, d)
        logp = logP[None, :] - 0.5 * np.sum(diff ** 2, axis=2)
        logp -= np.max(logp, axis=1, keepdims=True)
        post = np.exp(logp)
        post /= np.sum(post, axis=1, keepdims=True)

        mu = post @ xs  # (M, d)
        Exx = np.einsum("mk,kab->mab", post, xs_outer)
        cov = Exx - mu[:, :, None] * mu[:, None, :]  # (M, d, d)

        E += P[i] * np.einsum("m,mab->ab", W, cov)
        ADA = np.einsum("mab,bc,mcd->mad", cov, D, cov)
        E_ADA += P[i] * np.einsum("m,mad->ad", W, ADA)

    return 0.5 * (E + E.T), 0.5 * (E_ADA + E_ADA.T)


def mmse_and_deriv_trap2d(P: np.ndarray, xs: np.ndarray, H: np.ndarray, D: np.ndarray, dy: float = 0.14):
    """
    Machine-precision 2D trapezoidal quadrature over y in R^2 for Test 1.
    """
    HX = xs @ H.T  # (k, 2)
    lo = np.min(HX, axis=0) - 8.5
    hi = np.max(HX, axis=0) + 8.5
    g0 = np.arange(lo[0], hi[0] + dy, dy)
    g1 = np.arange(lo[1], hi[1] + dy, dy)
    Y0, Y1 = np.meshgrid(g0, g1, indexing="ij")
    Y = np.stack([Y0.ravel(), Y1.ravel()], axis=1)  # (N, 2)
    xs_outer = xs[:, :, None] * xs[:, None, :]
    logP = np.log(P)

    diff = Y[:, None, :] - HX[None, :, :]
    logw = logP[None, :] - 0.5 * np.sum(diff ** 2, axis=2) - np.log(2.0 * np.pi)
    m = np.max(logw, axis=1, keepdims=True)
    w = np.exp(logw - m)
    Z_y = np.sum(w, axis=1, keepdims=True)
    post = w / Z_y
    py = Z_y[:, 0] * np.exp(m[:, 0]) * (dy ** 2)

    mu = post @ xs
    Exx = np.einsum("nk,kab->nab", post, xs_outer)
    cov = Exx - mu[:, :, None] * mu[:, None, :]
    E = np.einsum("n,nab->ab", py, cov)
    ADA = np.einsum("nab,bc,ncd->nad", cov, D, cov)
    E_ADA = np.einsum("n,nad->ad", py, ADA)
    return 0.5 * (E + E.T), 0.5 * (E_ADA + E_ADA.T)


def main():
    rng = np.random.default_rng(20261127)

    print("=== Test 1: Gram invariance & exact directional derivative (d=2, non-commuting) ===")
    xs = np.array([[-1.2, 0.3], [0.8, -1.1], [0.4, 1.4], [-0.2, -0.5]])
    P = np.array([0.2, 0.3, 0.35, 0.15])
    H0 = np.array([[1.1, 0.4], [-0.3, 0.9]])
    S0 = H0.T @ H0
    # Orthogonal rotation Q: Q H0 has the same Gram matrix S0
    theta = 1.234
    Q_orth = np.array([[np.cos(theta), -np.sin(theta)], [np.sin(theta), np.cos(theta)]])
    B = np.array([[0.7, -0.5], [0.2, 1.3]])
    D = B @ B.T

    E_H0, E_ADA = mmse_and_deriv_trap2d(P, xs, H0, D)
    E_QH0, _ = mmse_and_deriv_trap2d(P, xs, Q_orth @ H0, D)
    E_sqrt, _ = mmse_and_deriv_trap2d(P, xs, sym_sqrt(S0), D)
    print(f"  ||E(H0) - E(Q H0)||_max      = {np.max(np.abs(E_H0 - E_QH0)):.3e}")
    print(f"  ||E(H0) - E(sqrt(S0))||_max  = {np.max(np.abs(E_H0 - E_sqrt)):.3e}")

    eps = 1e-5
    Ep, _ = mmse_and_deriv_trap2d(P, xs, sym_sqrt(S0 + eps * D), D)
    Em, _ = mmse_and_deriv_trap2d(P, xs, sym_sqrt(S0 - eps * D), D)
    neg_dE = -(Ep - Em) / (2.0 * eps)
    print(f"  ||-dE/dt - E[Cov D Cov]||_max = {np.max(np.abs(neg_dE - E_ADA)):.3e}")
    print(f"  eig(E[Cov D Cov] - E D E)     = {np.linalg.eigvalsh(E_ADA - E_H0 @ D @ E_H0)}")

    # Also test right-derivative at S0 = 0 (singular boundary!)
    S_zero = np.zeros((2, 2))
    E_zero, _ = mmse_and_deriv_trap2d(P, xs, S_zero, D)
    eps0 = 1e-6
    Ep_zero, _ = mmse_and_deriv_trap2d(P, xs, sym_sqrt(eps0 * D), D)
    neg_dE_zero = -(Ep_zero - E_zero) / eps0
    # At S0 = 0, Cov(X|Y) = Cov(X) deterministically, so E[Cov D Cov] = Cov(X) D Cov(X)!
    mu0 = P @ xs
    covX = ((xs - mu0).T * P) @ (xs - mu0)
    print(f"  At S0=0: ||-dE/dt|_0+ - Cov(X) D Cov(X)||_max = {np.max(np.abs(neg_dE_zero - covX @ D @ covX)):.3e}")

    print("\n=== Test 2: Random stress test (d=2, 20 trials: 10 full-rank, 5 rank-1, 5 singular S0/D or k=1) ===")
    min_eig_K_diff = np.inf
    min_eig_R_diff = np.inf
    min_eig_Q1_tight = np.inf
    max_commutator = 0.0

    for trial in range(20):
        if trial < 10:
            k = int(rng.integers(3, 7))
            xs_t = rng.normal(size=(k, 2))
            P_t = rng.dirichlet(np.ones(k))
            A0 = rng.normal(size=(2, 2))
            Bt = rng.normal(size=(2, 2))
        elif trial < 15:
            # Rank-1 singular support: E_X(S) is singular!
            k = int(rng.integers(2, 6))
            v = rng.normal(size=2)
            xs_t = np.outer(rng.normal(size=k), v)
            P_t = rng.dirichlet(np.ones(k))
            A0 = rng.normal(size=(2, 2))
            Bt = rng.normal(size=(2, 2))
        elif trial < 18:
            # Rank-1 singular S0 and rank-1 singular D
            k = int(rng.integers(3, 6))
            xs_t = rng.normal(size=(k, 2))
            P_t = rng.dirichlet(np.ones(k))
            u0, u1 = rng.normal(size=2), rng.normal(size=2)
            A0 = np.outer(u0, rng.normal(size=2))
            Bt = np.outer(u1, rng.normal(size=2))
        else:
            # Deterministic k=1 input: E_X(S) = 0 identically
            k = 1
            xs_t = rng.normal(size=(1, 2))
            P_t = np.array([1.0])
            A0 = rng.normal(size=(2, 2))
            Bt = rng.normal(size=(2, 2))

        S0_t = A0.T @ A0
        D_t = Bt @ Bt.T
        S1_t = S0_t + D_t
        AJ = rng.normal(size=(2, 2))
        J_t = AJ.T @ AJ + 0.25 * np.eye(2)
        max_commutator = max(max_commutator, np.linalg.norm(S0_t @ S1_t - S1_t @ S0_t))

        E0_t, _ = mmse_and_deriv_gh(P_t, xs_t, sym_sqrt(S0_t), D_t, n_gh=20)
        E1_t, _ = mmse_and_deriv_gh(P_t, xs_t, sym_sqrt(S1_t), D_t, n_gh=20)

        R0_t = (J_t + S0_t) - (J_t + S0_t) @ E0_t @ (J_t + S0_t)
        R1_t = (J_t + S1_t) - (J_t + S1_t) @ E1_t @ (J_t + S1_t)
        min_eig_R_diff = min(min_eig_R_diff, float(np.min(np.linalg.eigvalsh(R1_t - R0_t))))

        if trial < 10:
            K0_t = np.linalg.inv(E0_t) - S0_t
            K1_t = np.linalg.inv(E1_t) - S1_t
            min_eig_K_diff = min(min_eig_K_diff, float(np.min(np.linalg.eigvalsh(K1_t - K0_t))))
            # Tight crossing: choose J_tight = K0_t (exact equality E0 = (J_tight + S0)^{-1})
            if np.min(np.linalg.eigvalsh(K0_t)) > 1e-8:
                Q0_tight = np.linalg.inv(K0_t + S0_t) - E0_t
                Q1_tight = np.linalg.inv(K0_t + S1_t) - E1_t
                assert np.max(np.abs(Q0_tight)) < 1e-12
                min_eig_Q1_tight = min(min_eig_Q1_tight, float(np.min(np.linalg.eigvalsh(Q1_tight))))

    print(f"  max ||[S0, S1]||_F (non-commuting)        = {max_commutator:.3f}")
    print(f"  min eig(K(S1) - K(S0)) [full-rank]        = {min_eig_K_diff:+.6e}")
    print(f"  min eig(R(1) - R(0)) [all 20, incl. sing] = {min_eig_R_diff:+.6e}")
    print(f"  min eig(Q(1)) at exact crossing Q(0)=0    = {min_eig_Q1_tight:+.6e}")

    print("\n=== Test 3: d=3 non-commuting full-rank & rank-2 singular test ===")
    xs3 = rng.normal(size=(5, 3))
    P3 = np.array([0.15, 0.25, 0.2, 0.1, 0.3])
    A0_3 = rng.normal(size=(3, 3))
    B_3 = rng.normal(size=(3, 3))
    AJ_3 = rng.normal(size=(3, 3))
    S0_3 = A0_3.T @ A0_3
    D_3 = B_3 @ B_3.T
    S1_3 = S0_3 + D_3
    J_3 = AJ_3.T @ AJ_3 + 0.3 * np.eye(3)

    E0_3, E_ADA_3 = mmse_and_deriv_gh(P3, xs3, sym_sqrt(S0_3), D_3, n_gh=12)
    E1_3, _ = mmse_and_deriv_gh(P3, xs3, sym_sqrt(S1_3), D_3, n_gh=12)
    K0_3 = np.linalg.inv(E0_3) - S0_3
    K1_3 = np.linalg.inv(E1_3) - S1_3
    R0_3 = (J_3 + S0_3) - (J_3 + S0_3) @ E0_3 @ (J_3 + S0_3)
    R1_3 = (J_3 + S1_3) - (J_3 + S1_3) @ E1_3 @ (J_3 + S1_3)
    print(f"  d=3 eig(E[Cov D Cov] - E D E) = {np.linalg.eigvalsh(E_ADA_3 - E0_3 @ D_3 @ E0_3)}")
    print(f"  d=3 eig(K(S1) - K(S0))        = {np.linalg.eigvalsh(K1_3 - K0_3)}")
    print(f"  d=3 eig(R(1) - R(0))          = {np.linalg.eigvalsh(R1_3 - R0_3)}")

    assert min_eig_K_diff > 0.0
    assert min_eig_R_diff >= -1e-12
    assert min_eig_Q1_tight >= -1e-12
    assert np.min(np.linalg.eigvalsh(K1_3 - K0_3)) > 0.0
    assert np.min(np.linalg.eigvalsh(R1_3 - R0_3)) > 0.0
    print("\nALL MATRIX-SNR SINGLE-CROSSING TESTS PASSED.")


if __name__ == "__main__":
    main()
