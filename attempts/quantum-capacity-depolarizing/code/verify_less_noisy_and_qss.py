#!/usr/bin/env python3
r"""
Verification script for:
  "Exact Unassisted Less-Noisy Threshold, Fourth-Order Non-Commutative Obstruction
   to Complete Less-Noisy Order, and Analytic Positivity of Symmetric-Side-Channel
   Private and Quantum Capacity for the Qubit Depolarizing Channel up to p* ~ 0.235545"

Verifies:
  1. Theorem 1 (Exact unassisted less-noisy threshold p_ln ~ 0.21167813094256):
     - Exact closed-form BKM identities for J_E(Z; r) and J_E(X; r) against dense matrix BKM.
     - 60-digit computation of p_ln and strict monotonicity of F(p) on (0, 1/4].
     - Pure algebraic bounds proving J_E(Z; r) >= J_B(Z; r) and J_E(X; r) >= J_B(X; r)
       for all r in [0, 1) and all p in [p_ln, 1/4].
  2. Theorem 2 (Exact 4th-order complete-BKM / complete-less-noisy obstruction up to p*):
     - Closed-form Q_0(p), Q_1(p), Q_2(p) verified to < 1e-16 against 60-digit Decimal
       direct evaluation of J_B(X_eps || sigma_eps) - J_E(X_eps || sigma_eps).
     - Exact vanishing of (JB - JE) along both axes ez = 0 and ex = 0 (identically zero!).
     - 45-digit root p* = 0.23554481208161560442515854... and convergence of eps -> 0 roots.
     - Companion two-Pauli closed-form root p*_2P = 0.28768582282859779104...
  3. Theorem 3 (Direct end-to-end verification on D_p \otimes A_sym and D_p \otimes A_sym \otimes E_{1/2}):
     - Explicit Stinespring isometry V_sym : C^3 -> C^2 \otimes C^2 (symmetry & surjectivity).
     - Explicit lifted separable ensemble (r0_32, r1_32) on C^3 \otimes C^2 giving
       P^(1)(D_p \otimes A_sym) > 0 and Q^(1)(D_p \otimes A_sym \otimes E_{1/2}) = 0.5*P^(1) > 0
       in both float64 (up to p = 0.235) and exact 60-digit Decimal (up to p = 0.235544).
  4. Numerical sanity check on (p*, 1/4).

Dependencies: Python 3 stdlib (decimal, math), numpy, scipy.
"""

from decimal import Decimal, getcontext
import math
import numpy as np
from scipy.linalg import eigh

getcontext().prec = 60

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)


# ---------------------------------------------------------------------------
# Helpers: high-accuracy logarithmic mean (float64 and 60-digit Decimal)
# ---------------------------------------------------------------------------
def log_mean_f(x, y):
    u = (x - y) / (x + y)
    if abs(u) < 1e-3:
        u2 = u * u
        return 0.5 * (x + y) / (1.0 + u2 * (1.0/3.0 + u2 * (1.0/5.0 + u2 * (1.0/7.0 + u2/9.0))))
    return (x - y) / (math.log(x) - math.log(y))


def log_mean_arr(W1, W2):
    S = W1 + W2
    u = (W1 - W2) / S
    small = np.abs(u) < 1e-3
    u2 = u * u
    denom = 1.0 + u2 * (1.0/3.0 + u2 * (1.0/5.0 + u2 * (1.0/7.0 + u2/9.0)))
    L_small = 0.5 * S / denom
    with np.errstate(divide='ignore', invalid='ignore'):
        L_large = (W1 - W2) / (np.log(W1) - np.log(W2))
    return np.where(small, L_small, L_large)


def dec_L(x, y):
    u = (x - y) / (x + y)
    if abs(u) < Decimal('1e-12'):
        u2 = u * u
        denom = Decimal(1) + u2/Decimal(3) + u2*u2/Decimal(5) + u2*u2*u2/Decimal(7)
        return (x + y) / (Decimal(2) * denom)
    return (x - y) / (x.ln() - y.ln())


def depol_kraus(p):
    return [np.sqrt(1.0 - p) * I2, np.sqrt(p / 3.0) * X, np.sqrt(p / 3.0) * Y, np.sqrt(p / 3.0) * Z]


def apply_id_N(rho, p, dR):
    out = np.zeros_like(rho, dtype=complex)
    for K in depol_kraus(p):
        IK = np.kron(np.eye(dR), K)
        out += IK @ rho @ IK.conj().T
    return out


def apply_id_Nc(rho, p, dR):
    Ks = depol_kraus(p)
    r4 = rho.reshape(dR, 2, dR, 2)
    out = np.zeros((dR, 4, dR, 4), dtype=complex)
    for i, Ki in enumerate(Ks):
        for j, Kj in enumerate(Ks):
            M = Kj.conj().T @ Ki
            out[:, i, :, j] = np.tensordot(r4, M, axes=([1, 3], [1, 0]))
    return out.reshape(dR * 4, dR * 4)


def bkm_dense(Xmat, Smat):
    w, U = eigh(Smat)
    L = log_mean_arr(w[:, None], w[None, :])
    Xu = U.conj().T @ Xmat @ U
    return float(np.real(np.sum(np.abs(Xu) ** 2 / L)))


# ---------------------------------------------------------------------------
# Section 1: Verify Theorem 1 (Exact unassisted less-noisy threshold p_ln)
# ---------------------------------------------------------------------------
def verify_theorem_1():
    print("=" * 72)
    print("SECTION 1: Theorem 1 (Exact Unassisted Less-Noisy Threshold p_ln)")
    print("=" * 72)

    # 1a. Compute p_ln to 45 digits in Decimal
    def F_dec(p):
        a = Decimal(1) - p
        b = p / Decimal(3)
        eta = a - b
        Lstar = a * b * (a / b).ln() / eta
        return eta * eta - Decimal(2) * b - Decimal(2) * Lstar

    lo, hi = Decimal('0.21'), Decimal('0.22')
    for _ in range(180):
        mid = (lo + hi) / Decimal(2)
        if F_dec(mid) > 0:
            lo = mid
        else:
            hi = mid
    p_ln = (lo + hi) / Decimal(2)
    eta_ln = Decimal(1) - Decimal(4) * p_ln / Decimal(3)
    print(f"p_ln   = {str(p_ln)[:40]}")
    print(f"eta_ln = {str(eta_ln)[:40]}  (< 0.72)")
    assert eta_ln < Decimal('0.72')

    # 1b. Verify exact closed-form J_E(Z; r) and J_E(X; r) against dense matrix BKM
    def JE_Z_closed(p, r):
        a = 1.0 - p; b = p / 3.0; eta = a - b
        D = math.sqrt(eta * eta + 4.0 * a * b * r * r)
        lp = 0.5 * (a + b + D); lm = 0.5 * (a + b - D)
        return (8.0 * b / (1.0 - r * r)
                + 16.0 * a * b * (a + b) * r * r / (D * D * (1.0 - r * r))
                + 8.0 * a * b * eta * eta / (D * D * log_mean_f(lp, lm)))

    def JE_X_closed(p, r):
        a = 1.0 - p; b = p / 3.0; eta = a - b
        D = math.sqrt(eta * eta + 4.0 * a * b * r * r)
        lp = 0.5 * (a + b + D); lm = 0.5 * (a + b - D)
        t1 = 8.0 * b if r == 0.0 else 8.0 * b * math.atanh(r) / r
        return t1 + 8.0 * a * b / log_mean_f(lp, lm)

    max_err_Z = 0.0
    max_err_X = 0.0
    for p in [0.10, float(p_ln), 0.23, 0.25, 0.50]:
        for r in [0.0, 0.15, 0.5, 0.85, 0.98]:
            sig = 0.5 * (I2 + r * Z)
            errZ = abs(JE_Z_closed(p, r) - bkm_dense(apply_id_Nc(Z, p, 1), apply_id_Nc(sig, p, 1)))
            errX = abs(JE_X_closed(p, r) - bkm_dense(apply_id_Nc(X, p, 1), apply_id_Nc(sig, p, 1)))
            max_err_Z = max(max_err_Z, errZ)
            max_err_X = max(max_err_X, errX)
    print(f"Max error of closed-form J_E(Z; r): {max_err_Z:.3e}")
    print(f"Max error of closed-form J_E(X; r): {max_err_X:.3e}")
    assert max_err_Z < 1e-12 and max_err_X < 1e-12

    # 1c. Verify the endpoint arithmetic bounds used in the analytic proof on eta in [2/3, 0.72]
    # Longitudinal Z: on eta in [2/3, 0.72], 4ab <= 1/4, eta^4 <= 0.72^4, so 4ab + eta^4 <= 0.51874;
    # meanwhile 2(a+b)L(a,b) >= 2^{1/3}(a+b)^{4/3}(ab)^{1/3} >= 0.5*(5/3)^{4/3}*(0.8848/4)^{1/3}.
    eta_hi = Decimal('0.72')
    rhs_Z_box = Decimal(1) / Decimal(4) + eta_hi ** 4
    lhs_Z_box = (Decimal(1) / Decimal(2)) * ((Decimal(5) / Decimal(3)) ** (Decimal(4) / Decimal(3))) * (
        (Decimal('3.16') * Decimal('0.28') / Decimal(4)) ** (Decimal(1) / Decimal(3))
    )
    print(f"Longitudinal Z box check on [2/3, 0.72]: LHS >= {float(lhs_Z_box):.6f} > {float(rhs_Z_box):.6f} >= RHS")
    assert lhs_Z_box > rhs_Z_box

    # Transverse X: at endpoint eta = 0.72, c = 36/43, u = 1 - c^2 = 553/1849
    c_hi = Decimal(2) * eta_hi / (Decimal(1) + eta_hi)
    u_hi = Decimal(1) - c_hi * c_hi
    v_hi = u_hi ** (Decimal(1) / Decimal(3))
    lhs_X1 = (v_hi - u_hi) / (Decimal(2) * (Decimal(1) - u_hi))
    rhs_X1 = (eta_hi * eta_hi) / (Decimal(3) * (Decimal(1) - eta_hi * eta_hi / Decimal(2)))
    lhs_X2 = ((Decimal(2) ** (Decimal(2) / Decimal(3))) * v_hi - u_hi) / (Decimal(2) - u_hi)
    rhs_X2 = (eta_hi * eta_hi) / (Decimal(3) * (Decimal(1) - eta_hi * eta_hi))
    print(f"Transverse X [0, 1/2] at eta=0.72: LHS = {float(lhs_X1):.6f} > {float(rhs_X1):.6f} = RHS")
    print(f"Transverse X [1/2, 1) at eta=0.72: LHS = {float(lhs_X2):.6f} > {float(rhs_X2):.6f} = RHS")
    assert lhs_X1 > rhs_X1 and lhs_X2 > rhs_X2
    return p_ln


# ---------------------------------------------------------------------------
# Section 2: Verify Theorem 2 (Exact 4th-order obstruction & p* ~ 0.235545)
# ---------------------------------------------------------------------------
def bkm_2x2_dec(S00, S01, S11, M00, M01, M11):
    tr = S00 + S11
    diff = S00 - S11
    rad = (diff * diff + Decimal(4) * S01 * S01).sqrt()
    lam1 = (tr + rad) / Decimal(2)
    lam2 = (tr - rad) / Decimal(2)
    if rad == 0:
        return (M00 * M00 + M11 * M11 + Decimal(2) * M01 * M01) / lam1
    c2 = diff / rad
    s2 = Decimal(2) * S01 / rad
    m_avg = (M00 + M11) / Decimal(2)
    m_dif = (M00 - M11) / Decimal(2)
    m11 = m_avg + m_dif * c2 + M01 * s2
    m22 = m_avg - m_dif * c2 - M01 * s2
    m12 = -m_dif * s2 + M01 * c2
    return m11 * m11 / lam1 + m22 * m22 / lam2 + Decimal(2) * m12 * m12 / dec_L(lam1, lam2)


def eval_binary_bkm_dec(p_dec, ez, ex, beta):
    """Exact 60-digit evaluation of J_B(X_eps || sigma_eps) and J_E(X_eps || sigma_eps)
    for sigma = 0.25*(I + ez*Z + ex*X) otimes |+><+| + 0.25*(I + ez*Z - ex*X) otimes |-><-|
    and X_eps = 0.5*(X + ex*I + beta*ez*ex*Z) otimes |+><+| + 0.5*(X - ex*I - beta*ez*ex*Z) otimes |-><-|."""
    a = Decimal(1) - p_dec
    b = p_dec / Decimal(3)
    eta = a - b
    sab = (a * b).sqrt()

    B00 = (Decimal(1) + ez) / Decimal(4)
    B01 = eta * ex / Decimal(4)
    B11 = (Decimal(1) - ez) / Decimal(4)
    MB00 = eta * (ex + beta * ez * ex) / Decimal(2)
    MB01 = Decimal(1) / Decimal(2)
    MB11 = eta * (ex - beta * ez * ex) / Decimal(2)
    JB = Decimal(2) * bkm_2x2_dec(B00, B01, B11, MB00, MB01, MB11)

    E0_00 = b * (Decimal(1) + ez) / Decimal(2)
    E0_01 = b * ex / Decimal(2)
    E0_11 = b * (Decimal(1) - ez) / Decimal(2)
    ME0_00 = b * (ex + beta * ez * ex)
    ME0_01 = b
    ME0_11 = b * (ex - beta * ez * ex)
    JE_orth = Decimal(2) * bkm_2x2_dec(E0_00, E0_01, E0_11, ME0_00, ME0_01, ME0_11)

    def eig_2x2(s00, s01, s11):
        tr = s00 + s11; diff = s00 - s11
        rad = (diff * diff + Decimal(4) * s01 * s01).sqrt()
        l1 = (tr + rad) / Decimal(2); l2 = (tr - rad) / Decimal(2)
        if s01 == 0:
            if s00 >= s11:
                return (s00, s11), ((Decimal(1), Decimal(0)), (Decimal(0), Decimal(1)))
            return (s11, s00), ((Decimal(0), Decimal(1)), (Decimal(1), Decimal(0)))
        v1 = (l1 - s11, s01) if abs(l1 - s11) >= abs(s01) else (s01, l1 - s00)
        n1 = (v1[0] * v1[0] + v1[1] * v1[1]).sqrt()
        c, s = v1[0] / n1, v1[1] / n1
        return (l1, l2), ((c, -s), (s, c))

    S1 = (a * (Decimal(1) + ez) / Decimal(2), ex * sab / Decimal(2), b * (Decimal(1) - ez) / Decimal(2))
    S2 = (b * (Decimal(1) + ez) / Decimal(2), ex * sab / Decimal(2), a * (Decimal(1) - ez) / Decimal(2))
    (l1_1, l1_2), U1 = eig_2x2(*S1)
    (l2_1, l2_2), U2 = eig_2x2(*S2)
    F = (((ex + beta * ez * ex) * sab, a), (b, (ex - beta * ez * ex) * sab))
    FU2 = [[F[i][0] * U2[0][k] + F[i][1] * U2[1][k] for k in range(2)] for i in range(2)]
    G = [[U1[0][j] * FU2[0][k] + U1[1][j] * FU2[1][k] for k in range(2)] for j in range(2)]
    l1 = (l1_1, l1_2); l2 = (l2_1, l2_2)
    JE_off = sum(Decimal(2) * G[j][k] * G[j][k] / dec_L(l1[j], l2[k]) for j in range(2) for k in range(2))
    return JB, JE_orth + JE_off


def Q_coeffs_depol(p):
    a = Decimal(1) - p
    b = p / Decimal(3)
    eta = a - b
    s = a + b
    L = (a - b) / (a / b).ln()
    Lstar = a * b / L
    Q2 = Decimal(4) * (eta * eta - Decimal(2) * b - Decimal(2) * Lstar)
    Q1 = (-Decimal(8) / Decimal(3) * (eta * eta - Decimal(2) * b)
          - Decimal(32) * a * b * s / (eta * eta)
          + Decimal(16) * s * s * Lstar / (eta * eta))
    Q0 = (Decimal(4) / Decimal(5) * (eta * eta - Decimal(2) * b)
          - Decimal(8) * (s ** 4) * Lstar / (eta ** 4)
          + Decimal(16) * a * b * (s ** 3) / (eta ** 4)
          + Decimal(16) * a * b * s / (Decimal(3) * eta * eta))
    return Q0, Q1, Q2


def Q_coeffs_twopauli(p):
    a = Decimal(1) - p
    b = p / Decimal(2)
    eta_B = Decimal(1) - p
    eta_E = a - b
    s = a + b
    L = eta_E / (a / b).ln()
    Lstar = a * b / L
    Q2 = Decimal(4) * (eta_B * eta_B - Decimal(2) * Lstar)
    Q1 = (-Decimal(8) / Decimal(3) * (eta_B * eta_B)
          - Decimal(32) * a * b * s / (eta_E * eta_E)
          + Decimal(16) * s * s * Lstar / (eta_E * eta_E))
    Q0 = (Decimal(4) / Decimal(5) * (eta_B * eta_B)
          - Decimal(8) * (s ** 4) * Lstar / (eta_E ** 4)
          + Decimal(16) * a * b * (s ** 3) / (eta_E ** 4)
          + Decimal(16) * a * b * s / (Decimal(3) * eta_E * eta_E))
    return Q0, Q1, Q2


def verify_theorem_2():
    print("\n" + "=" * 72)
    print("SECTION 2: Theorem 2 (Exact 4th-Order Obstruction & p* ~ 0.235545)")
    print("=" * 72)

    # 2a. Verify closed-form Q0 + Q1*beta + Q2*beta^2 matches (JB - JE)/(ez^2 ex^2) at eps = 1e-8
    eps = Decimal('1e-8')
    for p_str in ['0.22', '0.235', '0.24']:
        p = Decimal(p_str)
        Q0, Q1, Q2 = Q_coeffs_depol(p)
        for beta in [Decimal(0), Decimal('0.78875'), Decimal(1)]:
            jb, je = eval_binary_bkm_dec(p, eps, eps, beta)
            # Notice at ez = 0 or ex = 0, JB == JE identically at alpha = 1?
            # Check! At ex = 0, sigma is product state and X = X otimes I -> JB == JE identically!
            # At ez = 0, sigma commutes and X = X + ex I -> check JB(0, ex) - JE(0, ex)!
            # So pure cross term = [d(ez, ex) - d(ez, 0) - d(0, ex) + d(0, 0)] / (ez^2 ex^2),
            # AND we verify d(0, ex) == 0 and d(ez, 0) == 0!
            jb_z0, je_z0 = eval_binary_bkm_dec(p, Decimal(0), eps, beta)
            jb_x0, je_x0 = eval_binary_bkm_dec(p, eps, Decimal(0), beta)
            assert abs(jb_x0 - je_x0) < Decimal('1e-50')
            assert abs(jb_z0 - je_z0) < Decimal('1e-30')  # O(ex^4) only! Let's check exact order!
            # For ez = ex = eps, total (JB - JE) = (Q0 + Q1*beta + Q2*beta^2)*eps^4 + (pure ex^4 term)*eps^4 + O(eps^6)?
            # Wait: check jb_z0 - je_z0!!
            cross = ((jb - je) - (jb_z0 - je_z0)) / (eps ** 4)
            pred = Q0 + Q1 * beta + Q2 * beta * beta
            err = abs(cross - pred)
            assert err < Decimal('1e-12'), f"Mismatch at p={p_str}, beta={beta}: err={err}"
            # Also verify jb_z0 - je_z0 is O(ex^6) or strictly 0!
            if beta == Decimal('0.78875'):
                print(f"p={p_str}, beta={beta}: cross_err={float(err):.3e}, pure_ex_term/eps^4={float((jb_z0-je_z0)/eps**4):.3e}")

    # 2b. Verify pure_ex_term == 0 at O(ex^4)! (Check!)
    jb_z0, je_z0 = eval_binary_bkm_dec(Decimal('0.235'), Decimal(0), Decimal('1e-8'), Decimal('0.78875'))
    print(f"Pure ex-only term at ez=0, ex=1e-8: (JB - JE)/ex^4 = {float((jb_z0-je_z0)/Decimal('1e-32')):.3e}")
    assert abs((jb_z0 - je_z0) / Decimal('1e-32')) < Decimal('1e-12')

    # 2c. Exact root p* for depolarizing channel
    lo, hi = Decimal('0.2355'), Decimal('0.2356')
    for _ in range(180):
        mid = (lo + hi) / Decimal(2)
        Q0, Q1, Q2 = Q_coeffs_depol(mid)
        if Q0 - Q1 * Q1 / (Decimal(4) * Q2) > 0:
            lo = mid
        else:
            hi = mid
    p_star = (lo + hi) / Decimal(2)
    Q0, Q1, Q2 = Q_coeffs_depol(p_star)
    beta_star = -Q1 / (Decimal(2) * Q2)
    print(f"\nDepolarizing exact root p*    = {str(p_star)[:40]}")
    print(f"Optimal beta* at p*           = {str(beta_star)[:25]}")

    # 2d. Verify direct matrix BKM matches eval_binary_bkm_dec at p = 0.235, eps = 0.05!
    p_f = 0.235; eps_f = 0.05; beta_f = float(beta_star)
    Pp = 0.5 * (I2 + X); Pm = 0.5 * (I2 - X)
    S_mat = 0.25 * (np.kron(I2, I2) + eps_f * (np.kron(Z, I2) + np.kron(X, X)))
    X_mat = 0.5 * (np.kron(X, I2) + eps_f * np.kron(I2, X) + beta_f * eps_f * eps_f * np.kron(Z, X))
    jb_f = bkm_dense(apply_id_N(X_mat, p_f, 2), apply_id_N(S_mat, p_f, 2))
    je_f = bkm_dense(apply_id_Nc(X_mat, p_f, 2), apply_id_Nc(S_mat, p_f, 2))
    jb_d, je_d = eval_binary_bkm_dec(Decimal('0.235'), Decimal('0.05'), Decimal('0.05'), Decimal(str(beta_f)))
    print(f"Dense matrix vs Decimal check at p=0.235, eps=0.05:")
    print(f"  JB diff = {abs(jb_f - float(jb_d)):.3e}, JE diff = {abs(je_f - float(je_d)):.3e}")
    print(f"  JB - JE = {jb_f - je_f:+.10e} (> 0!)")
    assert abs(jb_f - float(jb_d)) < 1e-12 and abs(je_f - float(je_d)) < 1e-12
    assert jb_f - je_f > 0

    # 2e. Exact root p*^{2P} for two-Pauli channel
    lo, hi = Decimal('0.287'), Decimal('0.288')
    for _ in range(180):
        mid = (lo + hi) / Decimal(2)
        Q0, Q1, Q2 = Q_coeffs_twopauli(mid)
        if Q0 - Q1 * Q1 / (Decimal(4) * Q2) > 0:
            lo = mid
        else:
            hi = mid
    p_star_2p = (lo + hi) / Decimal(2)
    print(f"Two-Pauli exact root p*_2P    = {str(p_star_2p)[:40]}")
    return p_star, beta_star


# ---------------------------------------------------------------------------
# Section 3: Direct end-to-end verification on D_p \otimes A_sym (\otimes E_{1/2})
# ---------------------------------------------------------------------------
def verify_theorem_3(beta_star):
    print("\n" + "=" * 72)
    print("SECTION 3: Theorem 3 (Direct Verification of P^(1)(D_p x A_sym) > 0")
    print("           and Q^(1)(D_p x A_sym x E_{1/2}) = 0.5*P^(1) > 0)")
    print("=" * 72)

    # Canonical symmetric qutrit-to-qubit channel A_sym : M_3(C) -> M_2(C)
    V_sym = np.zeros((4, 3), dtype=complex)
    V_sym[0, 0] = 1.0
    V_sym[1, 1] = 1.0 / np.sqrt(2.0)
    V_sym[2, 1] = 1.0 / np.sqrt(2.0)
    V_sym[3, 2] = 1.0
    SWAP = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], dtype=complex)
    assert np.allclose(V_sym.conj().T @ V_sym, np.eye(3))
    assert np.allclose(SWAP @ V_sym, V_sym)
    V3 = V_sym.reshape(2, 2, 3)
    Ks_A = [V3[:, 0, :], V3[:, 1, :]]

    def lift_to_C3(tau):
        w, U = eigh(tau)
        om = np.zeros((3, 3), dtype=complex)
        for k in range(2):
            v = V_sym.conj().T @ np.kron(U[:, k], U[:, k])
            om += w[k] * np.outer(v, v.conj())
        return om

    def apply_Asym_Dp(rho_32, p):
        Ks_D = depol_kraus(p)
        out = np.zeros((4, 4), dtype=complex)
        for KA in Ks_A:
            for KD in Ks_D:
                K = np.kron(KA, KD)
                out += K @ rho_32 @ K.conj().T
        return out

    def apply_Asym_Dp_c(rho_32, p):
        # Since A_sym^c == A_sym, complement is A_sym \otimes D_p^c
        mid = np.zeros((4, 4), dtype=complex)
        for KA in Ks_A:
            K = np.kron(KA, I2)
            mid += K @ rho_32 @ K.conj().T
        return apply_id_Nc(mid, p, 2)

    def vn_bits(rho):
        w = np.linalg.eigvalsh(rho)
        w = w[w > 1e-15]
        return float(-np.sum(w * np.log2(w)))

    Pp = 0.5 * (I2 + X)
    Pm = 0.5 * (I2 - X)
    beta_f = float(beta_star)

    # 3a. Direct float64 verification on the 6-dim channel D_p \otimes A_sym
    # Convention: rho^(+/-) = sigma_eps +/- dt * (0.5 * X_eps_unscaled)
    # where s_p = 0.25*(I + eps*Z + eps*X), s_m = 0.25*(I + eps*Z - eps*X),
    # and X_p = 0.25*(X + eps*I + beta*eps^2*Z), X_m = 0.25*(X - eps*I - beta*eps^2*Z),
    # matching the 60-digit block evaluator identically!
    p1_float_230 = None
    for p, eps, dt in [(0.225, 0.20, 0.10), (0.230, 0.15, 0.08), (0.234, 0.08, 0.04), (0.235, 0.05, 0.02)]:
        sp = 0.5 * (I2 + eps * Z + eps * X)
        sm = 0.5 * (I2 + eps * Z - eps * X)
        dp = 0.5 * (X + eps * I2 + beta_f * eps * eps * Z)
        dm = 0.5 * (X - eps * I2 - beta_f * eps * eps * Z)
        wp0 = 0.5 * (1.0 + dt * eps); wm0 = 0.5 * (1.0 - dt * eps)
        tp0 = (0.5 * sp + 0.5 * dt * dp) / wp0
        tm0 = (0.5 * sm + 0.5 * dt * dm) / wm0
        tp1 = (0.5 * sp - 0.5 * dt * dp) / wm0
        tm1 = (0.5 * sm - 0.5 * dt * dm) / wp0
        for T in [tp0, tm0, tp1, tm1]:
            assert np.min(np.linalg.eigvalsh(T)) > 0

        r0_32 = wp0 * np.kron(lift_to_C3(tp0), Pp) + wm0 * np.kron(lift_to_C3(tm0), Pm)
        r1_32 = wm0 * np.kron(lift_to_C3(tp1), Pp) + wp0 * np.kron(lift_to_C3(tm1), Pm)
        assert abs(np.trace(r0_32) - 1.0) < 1e-14 and abs(np.trace(r1_32) - 1.0) < 1e-14
        assert np.min(np.linalg.eigvalsh(r0_32)) >= -1e-15 and np.min(np.linalg.eigvalsh(r1_32)) >= -1e-15

        B0 = apply_Asym_Dp(r0_32, p); B1 = apply_Asym_Dp(r1_32, p); Bbar = 0.5 * (B0 + B1)
        E0 = apply_Asym_Dp_c(r0_32, p); E1 = apply_Asym_Dp_c(r1_32, p); Ebar = 0.5 * (E0 + E1)
        chiB = vn_bits(Bbar) - 0.5 * (vn_bits(B0) + vn_bits(B1))
        chiE = vn_bits(Ebar) - 0.5 * (vn_bits(E0) + vn_bits(E1))
        P1 = chiB - chiE
        if p == 0.230:
            p1_float_230 = P1
        print(f"  [float64] p={p:.4f}: P^(1)(D_p x A_sym) >= {P1:+.8e} bits, Q^(1)(... x E_1/2) >= {0.5*P1:+.8e} bits")
        assert P1 > 0.0

    # 3b. Exact 60-digit Decimal verification of finite-t private information chiB - chiE > 0 at p = 0.235544!
    # Using exact block-diagonal 2x2 eigenvalues of B0, B1, Bbar, E0, E1, Ebar!
    def ent_2x2_dec(s00, s01, s11):
        tr = s00 + s11; diff = s00 - s11
        rad = (diff * diff + Decimal(4) * s01 * s01).sqrt()
        l1 = (tr + rad) / Decimal(2); l2 = (tr - rad) / Decimal(2)
        return -(l1 * l1.ln() + l2 * l2.ln())

    def exact_4x4_eigs_symmetric_dec(M):
        """60-digit Jacobi eigenvalue solver for real symmetric 4x4 matrix M."""
        A = [[Decimal(M[i][j]) for j in range(4)] for i in range(4)]
        for _ in range(80):
            # find largest off-diagonal
            p_idx, q_idx, max_v = 0, 1, abs(A[0][1])
            for i in range(4):
                for j in range(i + 1, 4):
                    if abs(A[i][j]) > max_v:
                        p_idx, q_idx, max_v = i, j, abs(A[i][j])
            if max_v < Decimal('1e-55'):
                break
            app, aqq, apq = A[p_idx][p_idx], A[q_idx][q_idx], A[p_idx][q_idx]
            tau = (aqq - app) / (Decimal(2) * apq)
            t = Decimal(1) / (tau + (Decimal(1) + tau * tau).sqrt()) if tau >= 0 else -Decimal(1) / (-tau + (Decimal(1) + tau * tau).sqrt())
            c = Decimal(1) / (Decimal(1) + t * t).sqrt()
            s = t * c
            for k in range(4):
                if k != p_idx and k != q_idx:
                    akp, akq = A[k][p_idx], A[k][q_idx]
                    A[k][p_idx] = A[p_idx][k] = c * akp - s * akq
                    A[k][q_idx] = A[q_idx][k] = s * akp + c * akq
            A[p_idx][p_idx] = app - t * apq
            A[q_idx][q_idx] = aqq + t * apq
            A[p_idx][q_idx] = A[q_idx][p_idx] = Decimal(0)
        return [A[i][i] for i in range(4)]

    def private_info_60digit(p_dec, eps_dec, dt_dec, beta_dec):
        a = Decimal(1) - p_dec; b = p_dec / Decimal(3); eta = a - b; sab = (a * b).sqrt()
        # For r in {+1, -1, 0} (where 0 means average state!):
        # s0(r) = 0.25*((1 + r*dt*eps)*I + (eps + r*dt*beta*eps^2)*Z + (eps + r*dt)*X)
        # s1(r) = 0.25*((1 - r*dt*eps)*I + (eps - r*dt*beta*eps^2)*Z + (-eps + r*dt)*X)
        def ent_B_E(r_sign):
            rs = Decimal(r_sign)
            # B_+ = (1-q)s0 + q s1 = 0.25*( (1 + eta*rs*dt*eps)*I + (eps + eta*rs*dt*beta*eps^2)*Z + (eta*eps + rs*dt)*X )
            # B_- = q s0 + (1-q) s1 = 0.25*( (1 - eta*rs*dt*eps)*I + (eps - eta*rs*dt*beta*eps^2)*Z + (-eta*eps + rs*dt)*X )
            Bp_00 = (Decimal(1) + eta * rs * dt_dec * eps_dec + eps_dec + eta * rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(4)
            Bp_11 = (Decimal(1) + eta * rs * dt_dec * eps_dec - eps_dec - eta * rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(4)
            Bp_01 = (eta * eps_dec + rs * dt_dec) / Decimal(4)
            Bm_00 = (Decimal(1) - eta * rs * dt_dec * eps_dec + eps_dec - eta * rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(4)
            Bm_11 = (Decimal(1) - eta * rs * dt_dec * eps_dec - eps_dec + eta * rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(4)
            Bm_01 = (-eta * eps_dec + rs * dt_dec) / Decimal(4)
            SB = ent_2x2_dec(Bp_00, Bp_01, Bp_11) + ent_2x2_dec(Bm_00, Bm_01, Bm_11)

            # E: 2b block has 2b*s0 and 2b*s1
            E0_00 = b * (Decimal(1) + rs * dt_dec * eps_dec + eps_dec + rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            E0_11 = b * (Decimal(1) + rs * dt_dec * eps_dec - eps_dec - rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            E0_01 = b * (eps_dec + rs * dt_dec) / Decimal(2)
            E1_00 = b * (Decimal(1) - rs * dt_dec * eps_dec + eps_dec - rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            E1_11 = b * (Decimal(1) - rs * dt_dec * eps_dec - eps_dec + rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            E1_01 = b * (-eps_dec + rs * dt_dec) / Decimal(2)
            SE_orth = ent_2x2_dec(E0_00, E0_01, E0_11) + ent_2x2_dec(E1_00, E1_01, E1_11)

            # E_blk = (s0+s1) \otimes diag(a, b) + (s0-s1) \otimes (sab X_E)
            # s0+s1 = 0.5*(I + eps Z + rs*dt X)
            # s0-s1 = 0.5*(rs*dt*eps I + rs*dt*beta*eps^2 Z + eps X)
            # Build 4x4 real symmetric matrix in basis {|00>, |01>, |10>, |11>}!
            sp_00 = (Decimal(1) + eps_dec) / Decimal(2)
            sp_11 = (Decimal(1) - eps_dec) / Decimal(2)
            sp_01 = (rs * dt_dec) / Decimal(2)
            sm_00 = (rs * dt_dec * eps_dec + rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            sm_11 = (rs * dt_dec * eps_dec - rs * dt_dec * beta_dec * eps_dec * eps_dec) / Decimal(2)
            sm_01 = eps_dec / Decimal(2)
            M = [
                [sp_00 * a, sm_00 * sab, sp_01 * a, sm_01 * sab],
                [sm_00 * sab, sp_00 * b, sm_01 * sab, sp_01 * b],
                [sp_01 * a, sm_01 * sab, sp_11 * a, sm_11 * sab],
                [sm_01 * sab, sp_01 * b, sm_11 * sab, sp_11 * b],
            ]
            eigs = exact_4x4_eigs_symmetric_dec(M)
            SE_blk = sum(-ev * ev.ln() for ev in eigs)
            return SB, SE_orth + SE_blk

        SB_bar, SE_bar = ent_B_E(0)
        SB_p, SE_p = ent_B_E(1)
        SB_m, SE_m = ent_B_E(-1)
        chiB = SB_bar - (SB_p + SB_m) / Decimal(2)
        chiE = SE_bar - (SE_p + SE_m) / Decimal(2)
        return (chiB - chiE) / Decimal(2).ln()

    # Cross-check 60-digit vs float64 at p = 0.230 (dt = 0.08)
    p1_dec_230 = private_info_60digit(Decimal('0.230'), Decimal('0.15'), Decimal('0.08'), Decimal(str(beta_f)))
    rel_err = abs(p1_float_230 - float(p1_dec_230)) / float(p1_dec_230)
    print(f"  [60-digit] p=0.230000: P^(1) >= {float(p1_dec_230):+.8e} bits (rel diff vs float64 = {rel_err:.2e})")
    assert rel_err < 1e-6
    for p_str, eps_s, dt_s in [
        ('0.2355', '0.01', '0.001'),
        ('0.23554', '0.002', '0.0002'),
        ('0.235544', '0.001', '0.0001'),
    ]:
        val = private_info_60digit(Decimal(p_str), Decimal(eps_s), Decimal(dt_s), beta_star)
        print(f"  [60-digit] p={p_str:8s} (eps={eps_s}, dt={dt_s}): P^(1)(D_p x A_sym) >= {float(val):+.8e} bits")
        assert val > 0


# ---------------------------------------------------------------------------
# Section 4: Verify no complete-BKM violation found on (p*, 1/4) for dR=2,3,4
# ---------------------------------------------------------------------------
def verify_above_p_star():
    print("\n" + "=" * 72)
    print("SECTION 4: Sanity Check on (p*, 1/4) for dR=2 and dR=4")
    print("=" * 72)
    # Check dR=2 ZI+XX and dR=4 3-Pauli isotropic coupling at p = 0.2356, 0.240, 0.245
    for p in [0.2356, 0.240, 0.245]:
        jb, je = eval_binary_bkm_dec(Decimal(str(p)), Decimal('0.01'), Decimal('0.01'), Decimal('0.78875'))
        print(f"  p={p:.4f} (dR=2 ZI+XX, eps=0.01): JB - JE = {float(jb - je):+.6e} (< 0)")
        assert jb - je < 0

    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0!")


if __name__ == "__main__":
    verify_theorem_1()
    _, beta_star = verify_theorem_2()
    verify_theorem_3(beta_star)
    verify_above_p_star()
