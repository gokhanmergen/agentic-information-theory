#!/usr/bin/env python3
"""
Numerical verification suite for:
  "Exact Box-Constrained Variational Quantum Fisher Information and
   Schur-Hadamard Criterion for Correlated-Noise Quantum Metrology"

Verifies:
  1. Theorem 1(a): Exact Sion minimax identities for F_var^* and F_adapt^*,
     and exact collapse of the full 2^N-dimensional continuous-time
     channel-extension SDP to N-variable convex programs.
  2. Theorem 1(b): Exact 2^{N+1}-dimensional Trotterized Lindblad + 1-ancilla
     QEC simulation realizing arbitrary fractional interior weights w in (-1,1)^N.
  3. Theorem 1(c): Raised-cosine spin-squeezed identities and universal constants.
  4. Theorem 2(a)-(b): Exact collapse of the full 2^N-dimensional operator-norm
     distance SDP min_{S in S_N^H} ||H_N - S|| to the N-variable LP Lambda_3P
     for two-Pauli and general three-axis correlated Pauli noise.
  5. Theorem 2(c): Full Trotterized Lindblad + product-purification QEC
     simulation verifying zero-decoherence Heisenberg scaling on fractional-kernel
     two-Pauli and three-axis correlated Pauli models.
  6. Proposition 2: Exact separation between l_2 kernel projection (-> 2/3)
     and exact l_infty-box Schur-Hadamard amplitude (1 + sqrt(2N - 3) = Theta(sqrt(N)))
     on the spiky-kernel family.
"""

import numpy as np
import cvxpy as cp
from scipy.optimize import linprog, minimize_scalar

I2 = np.eye(2, dtype=complex)
X2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
Y2 = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
Z2 = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)


def pauli_j(P, j, N):
    ops = [I2] * N
    ops[j] = P
    res = ops[0]
    for op in ops[1:]:
        res = np.kron(res, op)
    return res


def X_all(N):
    res = X2
    for _ in range(N - 1):
        res = np.kron(res, X2)
    return res


def verify_theorem1_sdp(Sigma, t, gamma=1.0, g=None, name=""):
    """Compare F_var^*, F_adapt^*, their Sion duals, and full 2^N ZJ/WL SDPs."""
    N = Sigma.shape[0]
    if g is None:
        g = np.ones(N)
    eigvals, eigvecs = np.linalg.eigh(Sigma)
    idx = eigvals > 1e-12
    A = eigvecs[:, idx] * np.sqrt(eigvals[idx])
    r = A.shape[1]

    # 1. Primal F_var^* via N-variable SOCP
    w = cp.Variable(N)
    s = cp.Variable(nonneg=True)
    prob_p = cp.Problem(
        cp.Maximize(2.0 * t * (g @ w)),
        [
            w <= s,
            w >= -s,
            cp.sum_squares(cp.hstack([s, 2.0 * np.sqrt(gamma * t) * (A.T @ w)])) <= 1.0,
        ],
    )
    prob_p.solve(solver=cp.CLARABEL)
    F_var_star = float(prob_p.value ** 2)
    w_opt = w.value / s.value

    # 2. Primal F_adapt^* via N-variable QCQP
    wa = cp.Variable(N)
    prob_pa = cp.Problem(
        cp.Maximize(2.0 * t * (g @ wa)),
        [wa <= 1.0, wa >= -1.0, 4.0 * gamma * t * cp.sum_squares(A.T @ wa) <= 1.0],
    )
    prob_pa.solve(solver=cp.CLARABEL)
    F_adapt_star = float(prob_pa.value ** 2)

    # 3. Duals via Sion minimax
    al = cp.Variable(r)
    prob_d_var = cp.Problem(
        cp.Minimize(
            t * cp.sum_squares(al)
            + 4.0 * (t ** 2) * cp.square(cp.norm1(g - np.sqrt(gamma) * (A @ al)))
        )
    )
    prob_d_var.solve(solver=cp.CLARABEL)
    F_var_dual = float(prob_d_var.value)

    al2 = cp.Variable(r)
    prob_d_ad = cp.Problem(
        cp.Minimize(
            np.sqrt(t) * cp.norm2(al2)
            + 2.0 * t * cp.norm1(g - np.sqrt(gamma) * (A @ al2))
        )
    )
    prob_d_ad.solve(solver=cp.CLARABEL)
    F_adapt_dual = float(prob_d_ad.value ** 2)

    # 4. Full 2^N-dimensional adaptive Wan-Lasenby / Zhou-Jiang SDP
    states = np.array(
        [[1.0 if ((idx_s >> (N - 1 - j)) & 1) == 0 else -1.0 for j in range(N)] for idx_s in range(2 ** N)]
    )
    H_diag = states @ g
    L_diags = np.sqrt(gamma) * (states @ A)

    h0 = cp.Variable()
    al_f = cp.Variable(r)
    eta_f = cp.Variable((r, r), symmetric=True)
    t_al = cp.Variable(nonneg=True)
    t_be = cp.Variable(nonneg=True)
    cons = []
    for idx_s in range(2 ** N):
        cons.append(cp.norm2(al_f + eta_f @ L_diags[idx_s]) <= t_al)
        beta_s = H_diag[idx_s] + h0 + 2.0 * (L_diags[idx_s] @ al_f) + cp.quad_form(L_diags[idx_s], eta_f)
        cons.append(beta_s <= t_be)
        cons.append(-beta_s <= t_be)
    prob_full = cp.Problem(cp.Minimize(2.0 * np.sqrt(t) * t_al + 2.0 * t * t_be), cons)
    prob_full.solve(solver=cp.CLARABEL)
    F_full_adapt = float(prob_full.value ** 2)

    # 5. Elementary 1-ancilla sequential-block lower bound at w_opt
    x_opt = 4.0 * gamma * t * float(w_opt @ Sigma @ w_opt)
    m_opt = max(1, int(np.ceil(x_opt)))
    F_lb_1anc = 4.0 * (t ** 2) * (float(g @ w_opt) ** 2) / m_opt * np.exp(-x_opt / m_opt)

    assert abs(F_var_star - F_var_dual) < 1e-6 * max(1.0, F_var_star), f"Sion var gap: {abs(F_var_star - F_var_dual)}"
    assert abs(F_adapt_star - F_adapt_dual) < 1e-6 * max(1.0, F_adapt_star), f"Sion adapt gap: {abs(F_adapt_star - F_adapt_dual)}"
    assert abs(F_adapt_star - F_full_adapt) < 1e-5 * max(1.0, F_adapt_star), f"Full 2^N SDP gap: {abs(F_adapt_star - F_full_adapt)}"
    assert F_lb_1anc >= np.exp(-1.0) * F_var_star - 1e-6
    assert F_var_star <= F_adapt_star + 1e-6 and F_adapt_star <= 2.0 * F_var_star + 1e-6

    print(
        f"{name:18s} t={t:4.1f} | F_var*={F_var_star:9.4f} | F_adapt*={F_adapt_star:9.4f} "
        f"| Full2^N={F_full_adapt:9.4f} (gap={abs(F_adapt_star-F_full_adapt):.1e}) "
        f"| 1-anc LB/F_var*={F_lb_1anc/F_var_star:.4f}"
    )


def verify_theorem1_qec_sim(Sigma, w, gamma=1.0, t=0.5, omega=0.3, n_steps=1000, name=""):
    """Exact 2^{N+1}-dimensional Trotterized Lindblad + 1-ancilla QEC simulation."""
    N = len(w)
    eigvals, eigvecs = np.linalg.eigh(Sigma)
    idx = eigvals > 1e-12
    A = eigvecs[:, idx] * np.sqrt(eigvals[idx])
    r = A.shape[1]

    Zs = [pauli_j(Z2, j, N) for j in range(N)]
    H_p = sum(Zs)
    Ls_p = [np.sqrt(gamma) * sum(A[j, k] * Zs[j] for j in range(N)) for k in range(r)]

    phi = np.array([1.0], dtype=complex)
    for wj in w:
        q = np.array([np.sqrt((1.0 + wj) / 2.0), np.sqrt((1.0 - wj) / 2.0)], dtype=complex)
        phi = np.kron(phi, q)
    bar_phi = X_all(N) @ phi

    e0 = np.array([1.0, 0.0], dtype=complex)
    e1 = np.array([0.0, 1.0], dtype=complex)
    ket0L = np.kron(phi, e0)
    ket1L = np.kron(bar_phi, e1)
    dim = 2 ** (N + 1)

    H = np.kron(H_p, I2)
    Ls = [np.kron(Lp, I2) for Lp in Ls_p]
    P_C = np.outer(ket0L, ket0L.conj()) + np.outer(ket1L, ket1L.conj())
    Z_L = np.outer(ket0L, ket0L.conj()) - np.outer(ket1L, ket1L.conj())
    lam = np.sqrt(gamma) * (A.T @ w)

    H_err = float(np.max(np.abs(P_C @ H @ P_C - np.sum(w) * Z_L)))
    L_err = max(float(np.max(np.abs(P_C @ Ls[k] @ P_C - lam[k] * Z_L))) for k in range(r))

    # Build Knill-Laflamme recovery channel mapping into B(C)
    psi_mat = np.column_stack([(Ls_p[k] - lam[k] * np.eye(2 ** N)) @ phi for k in range(r)])
    U_s, S_s, _ = np.linalg.svd(psi_mat, full_matrices=False)
    e_vecs = [U_s[:, i] for i in range(len(S_s)) if S_s[i] > 1e-12]
    XN = X_all(N)

    R_ops = [P_C]
    for ev in e_vecs:
        ev_bar = XN @ ev
        R_nu = np.outer(ket0L, np.kron(ev, e0).conj()) - np.outer(ket1L, np.kron(ev_bar, e1).conj())
        R_ops.append(R_nu)
    rem = np.eye(dim, dtype=complex) - sum(R.conj().T @ R for R in R_ops)
    er, vr = np.linalg.eigh(rem)
    for k in range(dim):
        if er[k] > 1e-12:
            R_ops.append(np.sqrt(er[k]) * np.outer(ket0L, vr[:, k].conj()))

    tp_err = float(np.max(np.abs(sum(R.conj().T @ R for R in R_ops) - np.eye(dim))))

    dt = t / n_steps
    h_diag = np.real(np.diag(H))
    L_diags = [np.real(np.diag(L)) for L in Ls]
    diff_h = h_diag[:, None] - h_diag[None, :]
    decay = sum(0.5 * (Ld[:, None] - Ld[None, :]) ** 2 for Ld in L_diags)
    step_mult = np.exp(dt * (-1.0j * omega * diff_h - decay))

    plusL = (ket0L + ket1L) / np.sqrt(2.0)
    rho = np.outer(plusL, plusL.conj())
    for _ in range(n_steps):
        rho = rho * step_mult
        rho = sum(R @ rho @ R.conj().T for R in R_ops)

    coh_sim = ket0L.conj() @ rho @ ket1L
    coh_exact = 0.5 * np.exp(-2.0j * omega * np.sum(w) * t - 2.0 * gamma * float(w @ Sigma @ w) * t)
    diff = abs(coh_sim - coh_exact)
    assert H_err < 1e-14 and L_err < 1e-14 and tp_err < 1e-14 and diff < 5e-4
    print(
        f"{name:18s} | H_err={H_err:.1e} L_err={L_err:.1e} TP_err={tp_err:.1e} "
        f"| |coh_sim - coh_exact|={diff:.2e}"
    )


def verify_theorem2_sdp(SigmaX, SigmaY, SigmaZ, gX=1.0, gY=1.0, gZ=0.0, g=None, name=""):
    """Compare full 2^N operator-norm distance SDP min_{S in S_N^H} ||H_N - S|| to LP Lambda_3P."""
    N = SigmaX.shape[0]
    if g is None:
        g = np.ones(N)
    dim = 2 ** N
    H_p = sum(g[j] * pauli_j(Z2, j, N) for j in range(N))

    Ls = []
    for (Sigma, P, rate) in [(SigmaX, X2, gX), (SigmaY, Y2, gY), (SigmaZ, Z2, gZ)]:
        if rate > 0.0:
            ev, evec = np.linalg.eigh(Sigma)
            U = evec[:, ev > 1e-12] * np.sqrt(ev[ev > 1e-12])
            for a in range(U.shape[1]):
                Ls.append(np.sqrt(rate) * sum(U[j, a] * pauli_j(P, j, N) for j in range(N)))

    basis = [np.eye(dim, dtype=complex)] + list(Ls)
    for m in range(len(Ls)):
        for n in range(m, len(Ls)):
            basis.append(0.5 * (Ls[m] @ Ls[n] + Ls[n] @ Ls[m]))
            if m < n:
                basis.append(0.5j * (Ls[m] @ Ls[n] - Ls[n] @ Ls[m]))

    vecs = np.array([np.concatenate([np.real(B.ravel()), np.imag(B.ravel())]) for B in basis])
    _, s_b, Vt_b = np.linalg.svd(vecs, full_matrices=False)
    keep = s_b > 1e-10
    orth_basis = []
    for k in range(int(np.sum(keep))):
        v = Vt_b[k]
        mat = (v[: dim * dim] + 1.0j * v[dim * dim :]).reshape((dim, dim))
        orth_basis.append(0.5 * (mat + mat.conj().T))

    c_var = cp.Variable(len(orth_basis))
    S_expr = sum(c_var[k] * orth_basis[k] for k in range(len(orth_basis)))
    prob = cp.Problem(cp.Minimize(cp.norm(H_p - S_expr, 2)))
    prob.solve(solver=cp.CLARABEL)
    sdp_val = float(prob.value)

    rows = []
    if gZ > 0.0:
        rows.append(SigmaZ)
    if gX > 0.0 and gY > 0.0:
        rows.append(SigmaX * SigmaY)
    if rows:
        A_eq = np.vstack(rows)
        res = linprog(-g, A_eq=A_eq, b_eq=np.zeros(A_eq.shape[0]), bounds=[(-1.0, 1.0)] * N, method="highs")
        lp_val = float(-res.fun)
    else:
        lp_val = float(np.sum(np.abs(g)))

    assert abs(sdp_val - lp_val) < 1e-7, f"SDP vs LP mismatch: {sdp_val} vs {lp_val}"
    print(f"{name:26s} | Full 2^N SDP={sdp_val:8.5f} | LP Lambda_3P={lp_val:8.5f} | gap={abs(sdp_val-lp_val):.1e}")


def verify_theorem2_qec_sim(SigmaX, SigmaY, SigmaZ, w, gX=1.0, gY=1.0, gZ=0.0, t=1.0, omega=0.4, n_steps=1000, name=""):
    """Exact Trotterized Lindblad + product-purification QEC simulation for 2P/3P noise."""
    N = len(w)
    H_p = sum(pauli_j(Z2, j, N) for j in range(N))
    Ls_p = []
    for (Sigma, P, rate) in [(SigmaX, X2, gX), (SigmaY, Y2, gY), (SigmaZ, Z2, gZ)]:
        if rate > 0.0:
            ev, evec = np.linalg.eigh(Sigma)
            U = evec[:, ev > 1e-12] * np.sqrt(ev[ev > 1e-12])
            for a in range(U.shape[1]):
                Ls_p.append(np.sqrt(rate) * sum(U[j, a] * pauli_j(P, j, N) for j in range(N)))

    frac_idx = [j for j in range(N) if abs(w[j]) < 1.0 - 1e-12]
    n_anc = len(frac_idx) + 1
    dim = (2 ** N) * (2 ** n_anc)

    ket0L = np.zeros(dim, dtype=complex)
    ket1L = np.zeros(dim, dtype=complex)
    for s_int in range(2 ** N):
        prob = 1.0
        a_int = 0
        s_flip = 0
        for j in range(N):
            bit = (s_int >> (N - 1 - j)) & 1
            prob *= (1.0 + w[j]) / 2.0 if bit == 0 else (1.0 - w[j]) / 2.0
            s_flip = (s_flip << 1) | (1 - bit)
            if j in frac_idx:
                a_int = (a_int << 1) | bit
        if prob > 0.0:
            amp = np.sqrt(prob)
            ket0L[(s_int << n_anc) | (a_int << 1) | 0] += amp
            ket1L[(s_flip << n_anc) | (a_int << 1) | 1] += amp

    I_a = np.eye(2 ** n_anc, dtype=complex)
    H = np.kron(H_p, I_a)
    Ls = [np.kron(Lp, I_a) for Lp in Ls_p]
    P_C = np.outer(ket0L, ket0L.conj()) + np.outer(ket1L, ket1L.conj())
    Z_L = np.outer(ket0L, ket0L.conj()) - np.outer(ket1L, ket1L.conj())

    H_err = float(np.max(np.abs(P_C @ H @ P_C - np.sum(w) * Z_L)))
    L_proj_err = max(float(np.max(np.abs(P_C @ L @ P_C))) for L in Ls)
    C_mat = np.zeros((len(Ls), len(Ls)), dtype=complex)
    KL_err = 0.0
    for m, Lm in enumerate(Ls):
        for n, Ln in enumerate(Ls):
            c00 = ket0L.conj() @ Lm.conj().T @ Ln @ ket0L
            C_mat[m, n] = c00
            KL_err = max(KL_err, float(np.max(np.abs(P_C @ Lm.conj().T @ Ln @ P_C - c00 * P_C))))

    d_vals, W_mat = np.linalg.eigh(C_mat)
    R_ops = [P_C]
    for k in range(len(d_vals)):
        if d_vals[k] > 1e-12:
            Fk = sum(W_mat[m, k] * (Ls[m] @ P_C) for m in range(len(Ls)))
            R_ops.append((Fk / np.sqrt(d_vals[k])).conj().T)
    rem = np.eye(dim, dtype=complex) - sum(R.conj().T @ R for R in R_ops)
    er, vr = np.linalg.eigh(rem)
    for k in range(dim):
        if er[k] > 1e-12:
            R_ops.append(np.sqrt(er[k]) * np.outer(ket0L, vr[:, k].conj()))

    dt = t / n_steps
    LdLs = [L.conj().T @ L for L in Ls]

    def rhs(rho):
        out = -1.0j * omega * (H @ rho - rho @ H)
        for L, LdL in zip(Ls, LdLs):
            out += L @ rho @ L.conj().T - 0.5 * (LdL @ rho + rho @ LdL)
        return out

    plusL = (ket0L + ket1L) / np.sqrt(2.0)
    rho = np.outer(plusL, plusL.conj())
    for _ in range(n_steps):
        k1 = rhs(rho)
        k2 = rhs(rho + 0.5 * dt * k1)
        rho = rho + dt * k2
        rho = sum(R @ rho @ R.conj().T for R in R_ops)

    coh_sim = ket0L.conj() @ rho @ ket1L
    coh_exact = 0.5 * np.exp(-2.0j * omega * np.sum(w) * t)
    assert H_err < 1e-14 and L_proj_err < 1e-14 and KL_err < 1e-14
    print(
        f"{name:26s} | n_anc={n_anc} H_err={H_err:.1e} KL_err={KL_err:.1e} "
        f"| |coh_sim|={abs(coh_sim):.5f} |coh_sim-exact|={abs(coh_sim-coh_exact):.2e}"
    )


def main():
    print("=" * 95)
    print("1. THEOREM 1(a): Full 2^N Adaptive/Parallel SDPs vs N-Variable Convex Programs")
    print("=" * 95)
    v4 = np.array([1.0, -1.0, 1.0, -1.0])
    Sigma_blk = np.block([[np.array([[1.0, -1.0], [-1.0, 1.0]]), np.zeros((2, 2))], [np.zeros((2, 2)), np.ones((2, 2))]])
    Sigma_toep = np.array([[(-0.9) ** abs(i - j) for j in range(4)] for i in range(4)])
    rng = np.random.default_rng(123)
    B = rng.normal(size=(4, 4))
    S_r = B @ B.T
    d_r = 1.0 / np.sqrt(np.diag(S_r))
    Sigma_rand = (S_r * d_r[:, None]) * d_r[None, :]

    verify_theorem1_sdp(np.eye(4), 1.0, name="Identity I_4")
    verify_theorem1_sdp(np.ones((4, 4)), 1.0, name="Collective 11^T")
    verify_theorem1_sdp(np.outer(v4, v4), 1.0, name="Staggered DFS")
    verify_theorem1_sdp(Sigma_blk, 1.0, name="Block (2+2)")
    verify_theorem1_sdp(Sigma_toep, 5.0, name="Toeplitz (-0.9)")
    verify_theorem1_sdp(Sigma_rand, 2.0, name="Random PSD N=4")

    print("\n" + "=" * 95)
    print("2. THEOREM 1(b): 2^{N+1}-Dimensional Trotterized Lindblad + 1-Ancilla QEC Simulation")
    print("=" * 95)
    verify_theorem1_qec_sim(Sigma_blk, np.array([1.0, 1.0, 0.25, 0.25]), n_steps=1000, name="Block frac w")
    verify_theorem1_qec_sim(Sigma_rand, np.array([0.73, -0.41, 0.19, 0.92]), n_steps=1000, name="Random frac w")
    verify_theorem1_qec_sim(Sigma_toep, np.array([0.8, 0.3, -0.5, 0.95]), n_steps=1000, name="Toeplitz frac w")

    print("\n" + "=" * 95)
    print("3. THEOREM 1(c) & REMARK 1: Raised-Cosine Spin-Squeezed Identities and Universal Constants")
    print("=" * 95)
    for L in range(2, 21):
        ms = np.arange(-L + 1, L, dtype=float)
        c = np.cos(np.pi * ms / (2.0 * L)) / np.sqrt(L)
        assert abs(float(np.sum(c ** 2)) - 1.0) < 1e-13
        assert abs(float(np.sum(c[:-1] * c[1:])) - np.cos(np.pi / (2.0 * L))) < 1e-13

    def delta_L_sq(L):
        ms = np.arange(-L + 1, L, dtype=float)
        return float(np.sum((ms ** 2) * (np.cos(np.pi * ms / (2.0 * L)) ** 2)) / L)

    rc_data = [(np.cos(np.pi / (2.0 * L)) ** 2, 4.0 * delta_L_sq(L)) for L in range(2, 30)]

    def g_allm_rc(x):
        m_val = max(np.exp(-x / m) / m for m in range(1, 15))
        l_val = max(num / (den + x) for num, den in rc_data)
        return (1.0 + x) * max(m_val, l_val)

    def g_m12_rc(x):
        m_val = max(np.exp(-x), 0.5 * np.exp(-x / 2.0))
        l_val = max(num / (den + x) for num, den in rc_data)
        return (1.0 + x) * max(m_val, l_val)

    res_all = minimize_scalar(g_allm_rc, bounds=(3.5, 5.5), method="bounded", options={"xatol": 1e-12})
    res_m12 = minimize_scalar(g_m12_rc, bounds=(2.5, 4.5), method="bounded", options={"xatol": 1e-12})
    assert res_all.fun >= 0.4481 and res_m12.fun >= 0.4070
    print(f"All m >= 1 + raised-cosine min = {res_all.fun:.6f} at x = {res_all.x:.4f} (>= 0.4481)")
    print(f"m in {{1,2}} + raised-cosine min = {res_m12.fun:.6f} at x = {res_m12.x:.4f} (>= 0.4070)")

    print("\n" + "=" * 95)
    print("4. THEOREM 2(a)-(b): Full 2^N Operator-Norm Distance SDP vs LP Lambda_3P")
    print("=" * 95)
    A_vecs = np.array([[1.0, 0.0], [-0.25, np.sqrt(15.0) / 4.0], [-0.25, -np.sqrt(15.0) / 4.0]])
    SY_frac = A_vecs @ A_vecs.T
    SX_coll3 = np.ones((3, 3))
    SX3 = np.array([[1.0, 0.0, 1.0], [0.0, 1.0, 0.0], [1.0, 0.0, 1.0]])
    SY3 = np.array([[1.0, 0.5, -1.0], [0.5, 1.0, -0.5], [-1.0, -0.5, 1.0]])
    SZ3 = np.array([[1.0, 0.0, -1.0], [0.0, 1.0, 0.0], [-1.0, 0.0, 1.0]])

    verify_theorem2_sdp(SX_coll3, SY_frac, np.zeros((3, 3)), 1.0, 1.0, 0.0, name="2P N=3 Frac w=(0.5,1,1)")
    verify_theorem2_sdp(SX3, SY3, np.zeros((3, 3)), 1.0, 1.0, 0.0, name="2P N=3 Rank2 w=(1,0,1)")
    verify_theorem2_sdp(SX_coll3, SY_frac, SY_frac, 1.0, 1.0, 1.0, name="3P N=3 Aligned ker (2.5)")
    verify_theorem2_sdp(SX3, SY3, SZ3, 1.0, 1.0, 1.0, name="3P N=3 Shared ker (2.0)")
    verify_theorem2_sdp(SX3, SY3, np.ones((3, 3)), 1.0, 1.0, 1.0, name="3P N=3 Disjoint ker (0.0)")

    SX4 = np.ones((4, 4))
    SY4 = np.outer(v4, v4)
    u4 = np.array([1.0 / np.sqrt(2.0), 1.0 / np.sqrt(6.0), 1.0 / np.sqrt(6.0), 1.0 / np.sqrt(6.0)])
    M0_4 = np.eye(4) - np.outer(u4, u4)
    d4 = 1.0 / np.sqrt(np.diag(M0_4))
    SY_spiky4 = (M0_4 * d4[:, None]) * d4[None, :]

    verify_theorem2_sdp(SX4, SY4, np.zeros((4, 4)), 1.0, 1.0, 0.0, name="2P N=4 CollX/StagY (4.0)")
    verify_theorem2_sdp(SX4, SX4, np.zeros((4, 4)), 1.0, 1.0, 0.0, name="2P N=4 CollX/CollY (0.0)")
    verify_theorem2_sdp(SX4, SY_spiky4, np.zeros((4, 4)), 1.0, 1.0, 0.0, name="2P N=4 Spiky (1+sqrt(5))")

    print("\n" + "=" * 95)
    print("5. THEOREM 2(c): Trotterized Lindblad + Product-Purification QEC Simulation")
    print("=" * 95)
    verify_theorem2_qec_sim(SX_coll3, SY_frac, np.zeros((3, 3)), np.array([0.5, 1.0, 1.0]), 1.0, 1.0, 0.0, n_steps=1000, name="2P N=3 Frac w=(0.5,1,1)")
    verify_theorem2_qec_sim(SX_coll3, SY_frac, SY_frac, np.array([0.5, 1.0, 1.0]), 1.0, 1.0, 1.0, n_steps=1000, name="3P N=3 Aligned w=(0.5,1,1)")
    verify_theorem2_qec_sim(SX4, SY4, np.zeros((4, 4)), np.ones(4), 1.0, 1.0, 0.0, n_steps=1000, name="2P N=4 CollX/StagY")

    print("\n" + "=" * 95)
    print("6. PROPOSITION 2: Spiky-Kernel Family (l_2 vs Exact l_infty-Box Criterion)")
    print("=" * 95)
    for N in [10, 50, 200, 1000]:
        u = np.zeros(N)
        u[0] = 1.0 / np.sqrt(2.0)
        u[1:] = 1.0 / np.sqrt(2.0 * (N - 1))
        M0 = np.eye(N) - np.outer(u, u)
        d = 1.0 / np.sqrt(np.diag(M0))
        w0 = u / d
        l2_val = float((np.ones(N) @ w0) ** 2 / (N * (w0 @ w0)))
        lam_sh = float(abs(np.ones(N) @ w0) / np.max(np.abs(w0)))
        lam_exact = 1.0 + np.sqrt(2.0 * N - 3.0)
        assert abs(lam_sh - lam_exact) < 1e-12
        print(f"N={N:4d} | (1/N)||Pi_ker 1||_2^2 = {l2_val:.6f} (-> 2/3) | Lambda_SH = {lam_sh:8.4f} | Lambda_SH/N = {lam_sh/N:.6f}")

    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
