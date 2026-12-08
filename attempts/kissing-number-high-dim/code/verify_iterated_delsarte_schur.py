#!/usr/bin/env python3
"""
Reproducible verification script for:
  "Iterated Delsarte-Schur Bounds, Closed-Form Gegenbauer Off-Diagonal Growth,
   and Obstructions to Beating the Chabauty-Shannon-Wyner Kissing Exponent"

Checks:
  1. Exact algebraic identities and finite-d verification for the Levenshtein-
     Kabatiansky polynomial F_{k,d}(u) and its Riccati contraction bound.
  2. Closed-form two-term formula Phi(alpha, u) vs numerical integration and
     vs exact finite-d Gegenbauer polynomials (up to d = 2000).
  3. Exact critical thresholds alpha_CSW, alpha_match, alpha_KL, and the full
     Iterated Delsarte-Schur curve R_IDS(alpha) for [-1, alpha] U {1/2}.
  4. Non-asymptotic polynomial bound for [-1, 0] U {s} (exact constant at s=1/2)
     and contrast with 2-point Delsarte LP on [-1, 0] U {1/2}.
  5. Band-gap upper bound R_band(alpha, beta) for [-1, alpha] U [beta, 1/2].
  6. Numerical sanity check of the weighted heterogeneous constant-composition
     product barrier (extending 2026-12-02-codex-open-codes.md).
"""

import math
import numpy as np
from scipy.optimize import brentq, linprog
from scipy.special import roots_jacobi


# ---------------------------------------------------------------------------
# Core analytic functions
# ---------------------------------------------------------------------------

def kl_f(phi: float) -> float:
    """Kabatiansky-Levenshtein direct spherical-code exponent f_KL(phi)."""
    if phi >= math.pi / 2.0 - 1e-15:
        return 0.0
    s = math.sin(phi)
    a = (1.0 + s) / (2.0 * s)
    b = (1.0 - s) / (2.0 * s)
    return a * math.log2(a) - b * math.log2(b)


def Phi_exact(alpha: float, u: float) -> float:
    """
    Closed-form asymptotic exponent lim_{d->inf} (1/d) log2(F_{k_d,d}(u) / f_0)
    for 0 < alpha <= u <= 1:
      Phi(alpha, u) = (1/s) log2((u + sqrt(u^2 - alpha^2))/alpha)
                      - log2((u*s + sqrt(u^2 - alpha^2))/alpha),
    where s = sqrt(1 - alpha^2).
    """
    if alpha <= 0.0:
        return 0.0
    assert u >= alpha - 1e-14 and u <= 1.0 + 1e-14
    s = math.sqrt(1.0 - alpha * alpha)
    rad = math.sqrt(max(0.0, u * u - alpha * alpha))
    return (1.0 / s) * math.log2((u + rad) / alpha) - math.log2((u * s + rad) / alpha)


def dPhi_du_exact(alpha: float, u: float) -> float:
    s = math.sqrt(1.0 - alpha * alpha)
    rad = math.sqrt(max(0.0, u * u - alpha * alpha))
    return (alpha * alpha) / (math.log(2.0) * s * (u * s + rad))


def compute_levenshtein_angle():
    def g(phi):
        return kl_f(phi) + 0.5 * math.log2(1.0 - math.cos(phi))
    def dg(phi):
        h = 1e-8
        return (g(phi + h) - g(phi - h)) / (2.0 * h)
    theta_star = brentq(dg, 1.0, 1.2)
    c_star = -g(theta_star)
    return theta_star, c_star


THETA_STAR, C_STAR = compute_levenshtein_angle()
KL_OPT_KISS = 0.5 - C_STAR
CSW_KISS = math.log2(2.0 / math.sqrt(3.0))


def kl_opt_cos(u: float) -> float:
    """Classical optimized KL+cap-ratio upper exponent for max inner product u."""
    if u <= 0.0:
        return 0.0
    th = math.acos(min(1.0, max(-1.0, u)))
    if th >= THETA_STAR:
        return kl_f(th)
    return -0.5 * math.log2(1.0 - u) - C_STAR


# ---------------------------------------------------------------------------
# Section 1: Verify Gegenbauer polynomial F_{k,d}, Riccati contraction, and Phi
# ---------------------------------------------------------------------------

def check_riccati_and_kl_polynomial():
    print("=" * 78)
    print("CHECK 1: Levenshtein-Kabatiansky Polynomial, Riccati Contraction, and Phi")
    print("=" * 78)

    # 1a. Verify exact identity Phi(alpha, alpha) = CSW(arccos alpha) and Phi(alpha, 1) = KL(arccos alpha)
    for alpha in [0.05, 0.25, 1.0 / 3.0, 0.4, 0.45, 0.5, 0.8]:
        csw_a = -0.5 * math.log2(1.0 - alpha * alpha)
        kl_a = kl_f(math.acos(alpha))
        assert abs(Phi_exact(alpha, alpha) - csw_a) < 1e-13
        assert abs(Phi_exact(alpha, 1.0) - kl_a) < 1e-13
        # Check derivative dPhi/du against central difference
        for u in [alpha + 0.05, 0.5 * (alpha + 1.0), 0.95]:
            if u < 1.0 - 1e-5 and u > alpha + 1e-5:
                h = 1e-7
                fd = (Phi_exact(alpha, u + h) - Phi_exact(alpha, u - h)) / (2.0 * h)
                ex = dPhi_du_exact(alpha, u)
                assert abs(fd - ex) < 1e-7, f"dPhi mismatch: {fd} vs {ex}"
    print("  [PASS] Boundary identities Phi(a, a) = R_CSW, Phi(a, 1) = f_KL, and exact dPhi/du.")

    # 1b. Verify Riccati inequality r_+(x_j, u) <= r_j(u) <= r_+(x_j, u) + kappa*L/((1-kappa)*(d-2))
    #     and verify Gegenbauer coefficient positivity & exact f_0 for F_{k,d}(u)
    def Q_seq(d, k, u):
        qs = [1.0, u]
        for j in range(1, k + 1):
            qs.append(((2 * j + d - 2) * u * qs[-1] - j * qs[-2]) / (j + d - 2))
        return qs

    def r_plus_minus(x, u):
        disc = 1.0 - (1.0 - u * u) * (2.0 * x + 1.0) ** 2
        assert disc > 0.0
        sq = math.sqrt(disc)
        rp = ((2.0 * x + 1.0) * u + sq) / (2.0 * (x + 1.0))
        rm = ((2.0 * x + 1.0) * u - sq) / (2.0 * (x + 1.0))
        return rp, rm

    for alpha, u in [(0.25, 0.5), (1.0 / 3.0, 0.5), (0.4, 0.5), (0.25, 0.75)]:
        s_a = math.sqrt(1.0 - alpha * alpha)
        rho = (1.0 - s_a) / (2.0 * s_a)
        # Analytic max derivative |r_+'(x)| and contraction kappa on [0, rho]
        w_rho = math.sqrt(1.0 - (1.0 - u * u) * (2.0 * rho + 1.0) ** 2)
        rp_rho, rm_rho = r_plus_minus(rho, u)
        kappa = rm_rho / rp_rho
        assert kappa < 1.0
        # |d/dx r_+(x)| = r_+(x) * 2(1 - u^2) / (w(x)(u + w(x))) <= u * 2(1 - u^2) / (w_rho * (u + w_rho))
        L_bound = u * 2.0 * (1.0 - u * u) / (w_rho * (u + w_rho))

        for d in [200, 1000]:
            k = max(1, int(math.floor(rho * (d - 2))))
            qs = Q_seq(d, k, u)
            max_err = 0.0
            for j in range(k + 1):
                xj = j / (d - 2.0)
                rp, _ = r_plus_minus(xj, u)
                rj = qs[j + 1] / qs[j]
                err = rj - rp
                assert err >= -1e-14, f"Lower bound failed: err={err}"
                th_bound = kappa * L_bound / ((1.0 - kappa) * (d - 2.0))
                assert err <= th_bound + 1e-13, f"Upper bound failed: {err} > {th_bound}"
                max_err = max(max_err, err)
        print(f"  [PASS] Riccati bounds at (alpha={alpha:.4f}, u={u:.2f}): d=1000 max_err={max_err:.3e} <= {th_bound:.3e}")

    # 1c. Verify finite-d F_{k,d}(u)/f_0 convergence to Phi_exact(alpha, u) AND exact positivity at small d
    for d, k in [(12, 3), (24, 5)]:
        # Find exact largest root t of Q_k + Q_{k+1}
        us = np.linspace(1.0, -1.0, 20001)
        t_root = None
        for idx in range(1, len(us)):
            q_cur = Q_seq(d, k, us[idx])
            if q_cur[k] + q_cur[k + 1] <= 0.0:
                lo, hi = us[idx], us[idx - 1]
                for _ in range(60):
                    mid = 0.5 * (lo + hi)
                    qm = Q_seq(d, k, mid)
                    if qm[k] + qm[k + 1] > 0.0:
                        hi = mid
                    else:
                        lo = mid
                t_root = 0.5 * (lo + hi)
                break
        assert t_root is not None
        qt = Q_seq(d, k, t_root)
        assert all(qt[j] > 0.0 for j in range(k + 1))
        assert qt[k + 1] < 0.0 and abs(qt[k] + qt[k + 1]) < 1e-12
        # Exact Gauss-Jacobi quadrature for the spherical weight c_d (1-u^2)^{(d-3)/2}
        # verifies f_0 = m_k a_k Q_k(t)^2 AND all Gegenbauer coefficients >= 0
        xs, weights = roots_jacobi(2 * k + 5, (d - 3.0) / 2.0, (d - 3.0) / 2.0)
        weights /= np.sum(weights)
        # Compute m_j and S(u)
        ms = [((2 * j + d - 2) / (d - 2)) * math.comb(j + d - 3, j) for j in range(k + 1)]
        a_k = (k + d - 2) / (2 * k + d - 2)
        F_vals = np.zeros_like(xs)
        for idx, u_val in enumerate(xs):
            qu = Q_seq(d, k, u_val)
            S_u = sum(ms[j] * qt[j] * qu[j] for j in range(k + 1))
            F_vals[idx] = (u_val - t_root) * S_u * S_u
            if u_val <= t_root:
                assert F_vals[idx] <= 1e-12
        f0_num = float(np.sum(weights * F_vals))
        f0_exact = ms[k] * a_k * qt[k] * qt[k]
        assert abs(f0_num - f0_exact) / f0_exact < 1e-11
        # Check Gegenbauer coefficients c_ell = m_ell * <F, Q_ell> >= 0 for ell = 0 .. 2k+1
        for ell in range(2 * k + 2):
            q_ell = np.array([Q_seq(d, max(k, ell), u_val)[ell] for u_val in xs])
            proj = float(np.sum(weights * F_vals * q_ell))
            assert proj >= -1e-10 * f0_exact, f"Negative Gegenbauer coeff at ell={ell}: {proj}"
        # Check closed-form ratio F(u)/f_0 = m_k a_k / (u - t) * (Q_k(u) + Q_{k+1}(u))^2 at u = 0.8, 1.0
        for u_test in [0.8, 1.0]:
            if u_test > t_root + 1e-4:
                qu = Q_seq(d, k, u_test)
                S_u = sum(ms[j] * qt[j] * qu[j] for j in range(k + 1))
                lhs = (u_test - t_root) * S_u * S_u / f0_exact
                rhs = (ms[k] * a_k / (u_test - t_root)) * (qu[k] + qu[k + 1]) ** 2
                assert abs(lhs - rhs) / rhs < 1e-11
    print("  [PASS] Exact quadrature check of F_{k,d}: f_0, Gegenbauer nonnegativity, and F(u)/f_0 formula.")

    # 1d. Large-d convergence of (1/d) log2(F_{k,d}(u)/f_0) to Phi_exact(alpha, u)
    for alpha in [0.25, 1.0 / 3.0, 0.4]:
        s_a = math.sqrt(1.0 - alpha * alpha)
        rho = (1.0 - s_a) / (2.0 * s_a)
        d = 10000
        k = int(round(rho * (d - 2)))
        # Scaled recurrence at u = 0.5
        q0, q1, shift = 1.0, 0.5, 0.0
        for j in range(1, k + 1):
            q2 = ((2 * j + d - 2) * 0.5 * q1 - j * q0) / (j + d - 2)
            q0, q1 = q1, q2
            m = max(abs(q0), abs(q1))
            if m > 1e100 or (0.0 < m < 1e-100):
                q0 /= m
                q1 /= m
                shift += math.log2(m)
        log2_mk = (math.log2((2 * k + d - 2) / (d - 2))
                   + (math.lgamma(k + d - 2) - math.lgamma(k + 1) - math.lgamma(d - 2)) / math.log(2.0))
        a_k = (k + d - 2) / (2 * k + d - 2)
        emp = (log2_mk + math.log2(a_k / (0.5 - alpha)) + 2.0 * (math.log2(abs(q0 + q1)) + shift)) / d
        ex = Phi_exact(alpha, 0.5)
        assert abs(emp - ex) < 5e-4, f"Convergence check failed: {emp} vs {ex}"
        print(f"  [PASS] d=10000 convergence at alpha={alpha:.4f}, u=0.5: emp={emp:.6f}, Phi_exact={ex:.6f}, diff={abs(emp-ex):.2e}")


# ---------------------------------------------------------------------------
# Section 2: Verify exact thresholds & Iterated Delsarte-Schur bound R_IDS(alpha)
# ---------------------------------------------------------------------------

def R_IDS_exact(alpha0: float):
    """
    Optimal-stopping Iterated Delsarte-Schur upper bound for kissing codes
    with off-diagonal inner products in [-1, alpha0] U {1/2}.
    """
    if alpha0 <= 0.0:
        return 0.0, 0, 0
    # Exact J = ceil(1 / (1 - 2*alpha0)) - 1 using algebraic check alpha_j > 0
    J = 0
    alphas, ss = [], []
    while True:
        num = 1.0 - (J + 1) * (1.0 - 2.0 * alpha0)
        if num <= 1e-13:
            break
        alphas.append(num / (J + 2))
        ss.append(1.0 / (J + 2))
        J += 1
    phis = [Phi_exact(alphas[j], ss[j]) for j in range(J)]
    f1s = [kl_f(math.acos(alphas[j])) for j in range(J)]

    best_R = KL_OPT_KISS
    best_m = 0
    for m in range(1, J + 1):
        pref = 0.0
        cur_max = 0.0
        for j in range(m):
            cur_max = max(cur_max, pref + f1s[j])
            pref += phis[j]
        term = pref + (0.0 if m == J else kl_opt_cos(1.0 / (m + 2)))
        cur_max = max(cur_max, term)
        if cur_max < best_R:
            best_R = cur_max
            best_m = m
    return best_R, best_m, J


def check_thresholds_and_ids():
    print("\n" + "=" * 78)
    print("CHECK 2: Exact Critical Thresholds & Iterated Delsarte-Schur Bound R_IDS(alpha)")
    print("=" * 78)

    alpha_csw = brentq(lambda a: kl_f(math.acos(a)) - CSW_KISS, 0.2, 0.45)

    def excess_over_fKL(a0):
        r, _, _ = R_IDS_exact(a0)
        return r - kl_f(math.acos(a0))

    # Bisection for alpha_match (largest alpha where R_IDS(alpha) == f_KL(arccos(alpha)))
    lo, hi = 0.449, 0.450
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if excess_over_fKL(mid) <= 1e-14:
            lo = mid
        else:
            hi = mid
    alpha_match = lo

    kl_third = kl_f(math.acos(1.0 / 3.0))
    alpha_kl = brentq(lambda a: Phi_exact(a, 0.5) + kl_third - KL_OPT_KISS, 0.475, 0.485)

    print(f"  CSW kissing exponent:       {CSW_KISS:.10f}")
    print(f"  Classical KL opt exponent:  {KL_OPT_KISS:.10f} (theta* = {math.degrees(THETA_STAR):.6f} deg)")
    print(f"  alpha_CSW:                  {alpha_csw:.10f} (angle = {math.degrees(math.acos(alpha_csw)):.6f} deg)")
    print(f"  Phi(alpha_CSW, 1/2):        {Phi_exact(alpha_csw, 0.5):.10f} (excess over CSW: {CSW_KISS - Phi_exact(alpha_csw, 0.5):.10f})")
    print(f"  alpha_match:                {alpha_match:.10f} (angle = {math.degrees(math.acos(alpha_match)):.6f} deg)")
    print(f"  alpha_KL:                   {alpha_kl:.10f} (angle = {math.degrees(math.acos(alpha_kl)):.6f} deg)")

    # Verify exact match R_IDS(alpha) == f_KL(arccos(alpha)) on a dense grid in [0.001, alpha_match - 1e-6]
    for a in np.linspace(0.001, alpha_match - 1e-6, 400):
        r, m, J = R_IDS_exact(float(a))
        fk = kl_f(math.acos(float(a)))
        assert abs(r - fk) < 1e-12, f"Match failed at a={a}: {r} vs {fk}"
    print("  [PASS] Verified R_IDS(alpha) == f_KL(arccos alpha) on 400-point grid in (0, alpha_match].")

    # Verify strict beats over CSW at key lattice-norm values
    r_quarter, m_q, J_q = R_IDS_exact(0.25)
    r_third, m_t, J_t = R_IDS_exact(1.0 / 3.0)
    assert J_q == 1 and abs(r_quarter - kl_f(math.acos(0.25))) < 1e-12 and r_quarter < CSW_KISS
    assert J_t == 2 and abs(r_third - kl_f(math.acos(1.0 / 3.0))) < 1e-12 and r_third < CSW_KISS
    print(f"  [PASS] alpha=1/4 (J={J_q}): R_IDS = {r_quarter:.8f} < CSW ({CSW_KISS:.8f})")
    print(f"  [PASS] alpha=1/3 (J={J_t}): R_IDS = {r_third:.8f} < CSW ({CSW_KISS:.8f})")

    # Verify exact Schur-orbit recursion algebra against closed form
    for a0 in [0.0, 0.25, 1.0 / 3.0, 0.4, 0.47]:
        a, s = a0, 0.5
        for j in range(15):
            a_cf = (1.0 - (j + 1) * (1.0 - 2.0 * a0)) / (j + 2)
            s_cf = 1.0 / (j + 2)
            assert abs(a - a_cf) < 1e-13 and abs(s - s_cf) < 1e-13
            a = (a - s * s) / (1.0 - s * s)
            s = s / (1.0 + s)
    print("  [PASS] Verified exact closed-form Schur orbit (alpha_j, s_j).")


# ---------------------------------------------------------------------------
# Section 3: Non-asymptotic polynomial bound for [-1, 0] U {s} & 2-point LP contrast
# ---------------------------------------------------------------------------

def check_polynomial_bound_and_lp_contrast():
    print("\n" + "=" * 78)
    print("CHECK 3: Non-Asymptotic Polynomial Bound for [-1, 0] U {s} & 2-Point LP Contrast")
    print("=" * 78)

    # Exact unwind of M_0 <= 2d + d*s_0*(s_0+1)*M_1 and M_j <= a_j + b_j*M_{j+1} (j=1..d-2), M_{d-1} <= 2
    def exact_poly_bound(d: int, s0: float) -> float:
        c = 1.0 / s0
        M = 2.0  # M_{d-1} <= 2 on S^0
        for j in range(d - 2, 0, -1):
            a_j = 2.0 * (1.0 + (c - 1.0) * (c + j) / j)
            b_j = (c + j - 1.0) * (c + j + 1.0) / (j * (c + j))
            M = a_j + b_j * M
        return 2.0 * d + d * s0 * (s0 + 1.0) * M

    # At s0 = 1/2 (c = 2):
    #   b_j = (j+1)(j+3) / (j(j+2)), prod_{i=1}^{j-1} b_i = j(j+2)/3
    #   a_j = 2(1 + (j+2)/j) = 4 + 4/j
    #   M_1 <= sum_{j=1}^{d-2} (4 + 4/j) * j(j+2)/3 + 2 * (d-1)(d+1)/3
    #        = (4/3) sum_{j=1}^{d-2} (j^2 + 3j + 2) + (2/3)(d^2 - 1)
    #        = (4/9) d^3 + O(d^2)
    #   M_0 <= 2d + (3/4) d * M_1 = (1/3) d^4 + O(d^3) !!
    # Verify exact closed form of sum_{j=1}^{d-2} (4/3)(j+1)(j+2) + (2/3)(d^2-1):
    #   sum_{j=1}^{n} (j+1)(j+2) = (n+1)(n+2)(n+3)/3 - 2
    for d in [10, 24, 50, 100, 200]:
        val = exact_poly_bound(d, 0.5)
        n = d - 2
        m1_closed = (4.0 / 3.0) * ((n + 1) * (n + 2) * (n + 3) / 3.0 - 2.0) + (2.0 / 3.0) * (d * d - 1.0)
        m0_closed = 2.0 * d + 0.75 * d * m1_closed
        # Also verify exact simplified polynomial:
        #   m1_closed = (4/9)(d^3 - d) - 8/3 + (2/3)(d^2 - 1) = (4/9)d^3 + (2/3)d^2 - (4/9)d - 10/3
        #   m0_closed = (1/3)d^4 + (1/2)d^3 - (1/3)d^2 - (1/2)d
        m0_poly = (d**4) / 3.0 + (d**3) / 2.0 - (d**2) / 3.0 - d / 2.0
        assert abs(val - m0_closed) / m0_closed < 1e-12
        assert abs(val - m0_poly) / m0_poly < 1e-12
        # Check D_d root lattice (2*d*(d-1)) and E_8 (240 at d=8) lie below bound
        assert 2 * d * (d - 1) <= val
    assert 240 <= exact_poly_bound(8, 0.5)
    print(f"  [PASS] Exact closed-form bound at s=1/2: M_0(d) = (1/3) d^4 + (1/2) d^3 - (1/3) d^2 - (1/2) d.")
    print(f"         d=8: M_0={exact_poly_bound(8, 0.5):.1f} (>= E_8=240); d=100: M_0={exact_poly_bound(100, 0.5):.1f} (~(1/3)*1e8)")

    # Verify polynomial scaling d^(1/s + 2) for s = 1/3 (c=3 -> O(d^5)) and s = 2/3 (c=3/2 -> O(d^2) via Gram rank!)
    for s0, exp_target in [(0.5, 4.0), (1.0 / 3.0, 5.0)]:
        r1 = exact_poly_bound(100, s0)
        r2 = exact_poly_bound(200, s0)
        emp_exp = math.log2(r2 / r1)
        assert abs(emp_exp - exp_target) < 0.15
        print(f"  [PASS] s0={s0:.4f}: doubling ratio log2(M(200)/M(100)) = {emp_exp:.4f} (theory {exp_target:.1f})")

    # Contrast with 2-point Delsarte LP on [-1, 0] U {1/2} at d = 24, 48, 80
    def gegenbauer_mat(d, deg, ts):
        P = np.zeros((deg + 1, len(ts)))
        P[0, :] = 1.0
        P[1, :] = ts
        for k in range(1, deg):
            P[k + 1, :] = ((2 * k + d - 2) * ts * P[k, :] - k * P[k - 1, :]) / (k + d - 2)
        return P

    ts = np.concatenate([np.linspace(-1.0, 0.0, 300), np.array([0.5])])
    for d, deg in [(24, 16), (48, 20), (80, 26), (120, 30)]:
        P = gegenbauer_mat(d, deg, ts)
        res = linprog(np.ones(deg), A_ub=P[1:, :].T, b_ub=-np.ones(len(ts)), bounds=(0, None), method="highs")
        assert res.success
        lp_val = 1.0 + res.fun
        poly_val = exact_poly_bound(d, 0.5)
        print(f"  [INFO] Contrast at d={d:3d} ([-1,0]U{{1/2}}): 2-pt LP (deg {deg}) = {lp_val:12.1f} (rate {math.log2(lp_val)/d:.4f}) vs IDS poly = {poly_val:10.1f}")
        if d >= 120:
            assert lp_val > poly_val


# ---------------------------------------------------------------------------
# Section 4: Band-gap upper bound R_band(alpha, beta) for [-1, alpha] U [beta, 1/2]
# ---------------------------------------------------------------------------

def R_band(alpha: float, beta: float) -> float:
    assert 0.0 <= alpha < beta <= 0.5
    f1 = kl_f(math.acos(alpha)) if alpha > 0.0 else 0.0
    ss = np.linspace(beta, 0.5, 400)
    mx = max(Phi_exact(alpha, float(s)) + kl_opt_cos((0.5 - s * s) / (1.0 - s * s)) for s in ss)
    return max(f1, mx)


def check_band_gap():
    print("\n" + "=" * 78)
    print("CHECK 4: Band-Gap Upper Bound R_band(alpha, beta) for [-1, alpha] U [beta, 1/2]")
    print("=" * 78)

    cases = [
        (0.0, 0.25),
        (0.0, 1.0 / 3.0),
        (0.0, 0.45),
        (0.0, 0.49),
        (0.10, 0.45),
        (0.20, 0.40),
        (0.25, 0.45),
        (0.25, 0.49),
    ]
    for a, b in cases:
        rb = R_band(a, b)
        status = "< CSW!" if rb < CSW_KISS else ("< KL_opt" if rb < KL_OPT_KISS else ">= KL_opt")
        print(f"  gap=({a:.2f}, {b:.2f}): R_band = {rb:.6f}  [{status}]")
        assert rb < KL_OPT_KISS - 1e-4

    # Verify (0, 0.49) beats CSW strictly!
    assert R_band(0.0, 0.49) < CSW_KISS
    # Verify exact cancellation at s = alpha <= 0.29017: Phi(alpha, alpha) + kl_opt((1/2 - alpha^2)/(1 - alpha^2)) == KL_OPT_KISS
    for a in [0.05, 0.15, 0.25, 0.28]:
        val = Phi_exact(a, a) + kl_opt_cos((0.5 - a * a) / (1.0 - a * a))
        assert abs(val - KL_OPT_KISS) < 1e-11
    print("  [PASS] Verified exact collapse to KL_OPT_KISS at gap width -> 0 (s = alpha <= 0.29017).")


# ---------------------------------------------------------------------------
# Section 5: Numerical check of Weighted Heterogeneous Constant-Composition Barrier
# ---------------------------------------------------------------------------

def check_constant_composition_barrier():
    print("\n" + "=" * 78)
    print("CHECK 5: Weighted Heterogeneous Constant-Composition Product Barrier")
    print("=" * 78)

    # Test an asymmetric (non-vertex-transitive) finite constellation mu on S^2 (m=3)
    # and verify via exact Sinkhorn/dual optimization that E_cc(mu, 1/2) / 3 <= CSW_KISS * ln 2!
    rng = np.random.default_rng(42)
    m = 3
    K = 12
    pts = rng.normal(size=(K, m))
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    # Non-uniform weights mu
    mu = rng.dirichlet(np.ones(K) * 1.5)
    G = pts @ pts.T  # Gram matrix, G_ii = 1

    # Solve primal Sanov problem:
    #   min_{W >= 0} sum_{i,j} W_ij ln(W_ij / (mu_i mu_j))
    #   s.t. sum_j W_ij = mu_i, sum_i W_ij = mu_j, sum_{i,j} W_ij G_ij >= 0.5
    # Using exact Sinkhorn scaling for fixed tilting parameter t >= 0!
    def sinkhorn_dual(t):
        # For fixed t >= 0, maximize over lambda:
        #   2 sum_i mu_i lambda_i - ln sum_{i,j} mu_i mu_j exp(t G_ij + lambda_i + lambda_j)
        # Equivalent to Sinkhorn scaling on K_ij = exp(t G_ij) with marginals mu!
        A = np.exp(t * G)
        u = np.ones(K)
        for _ in range(300):
            v = mu / (A @ u)
            u = mu / (A.T @ v)
            # Keep symmetry u = v
            u = np.sqrt(u * v)
        # W_ij = u_i u_j A_ij has marginals mu (when converged)
        W = np.outer(u, u) * A
        W /= np.sum(W)
        # Dual value with lambda_i = ln(u_i / mu_i)
        lam = np.log(u / mu)
        # Verify Jensen + PD inequality directly:
        # 2 E_mu[lam] - ln sum mu_i mu_j exp(t G_ij + lam_i + lam_j)
        # = 2(E_mu[lam] - ln E_mu[e^lam]) - ln E_{mu_tilde x mu_tilde}[exp(t G)]
        mu_tilde = mu * np.exp(lam)
        Z_lam = float(np.sum(mu_tilde))
        mu_tilde /= Z_lam
        jensen_term = 2.0 * (float(np.sum(mu * lam)) - math.log(Z_lam))
        assert jensen_term <= 1e-12
        pd_energy = float(mu_tilde @ A @ mu_tilde)
        # Compare against uniform sphere S^{m-1} energy E_{sigma_m}[exp(t <U,V>)]
        # On S^2 (m=3), <U,V> is Uniform[-1, 1], so E[e^{t U}] = sinh(t) / t!
        unif_energy = math.sinh(t) / t if t > 1e-9 else 1.0
        assert pd_energy >= unif_energy - 1e-12, f"PD failed: {pd_energy} < {unif_energy}"
        dual_val = t * 0.5 + jensen_term - math.log(pd_energy)
        mean_ip = float(np.sum(W * G))
        return dual_val, mean_ip, jensen_term, pd_energy, unif_energy

    # Maximize dual over t in [0, 8]
    ts = np.linspace(0.1, 8.0, 160)
    best_dual = -1e9
    best_t = 0.0
    for t in ts:
        dv, mip, jt, pde, ue = sinkhorn_dual(float(t))
        if dv > best_dual:
            best_dual = dv
            best_t = float(t)

    rate_bits_per_dim = best_dual / (m * math.log(2.0))
    assert rate_bits_per_dim <= CSW_KISS + 1e-10
    print(f"  [PASS] Asymmetric S^2 constellation (K={K}): E_cc/(m ln 2) = {rate_bits_per_dim:.6f} <= CSW ({CSW_KISS:.6f}) at t*={best_t:.2f}")
    print("  [PASS] Verified Jensen term <= 0 and PD energy >= sinh(t)/t at all 160 tilting points.")


def main():
    check_riccati_and_kl_polynomial()
    check_thresholds_and_ids()
    check_polynomial_bound_and_lp_contrast()
    check_band_gap()
    check_constant_composition_barrier()
    print("\nALL VERIFICATION CHECKS PASSED WITH EXIT STATUS 0.")


if __name__ == "__main__":
    main()
