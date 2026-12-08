#!/usr/bin/env python3
"""
Verification script for cone-conditioned pair-energy equivalence and
high-rate phase separation for the AWGN reliability function.

Verifies:
1. Exact rational identities for spherical cap geometry and overlap reduction.
2. Exact analytical identities for Gallager's cutoff rate R_0(P), the
   (Y_parallel, rho) saddle-point exponent for single pairs and sphere packing.
3. Strict dominance psi_P(F, R) > psi(F, R) > phi_old(F, R) > F/4 and
   monotonicity of F -> F - (R - psi_P(F, R))_+.
4. Quantitative comparison of certified pair-energy regimes on Gallager's
   expurgated branch 0 < R <= R_x(P) across SNRs P in [1, 1e6].
5. Exact finite-block subcode-averaging identity and positive-definite kernel
   lower bound S(C) >= M * E[exp(-nP(1-T)/4)] - 1 on concrete spherical codes.
"""

from fractions import Fraction as Q
from itertools import combinations
import math
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar
from scipy.special import gammaln


def E_ex(R: float, P: float) -> float:
    return 0.25 * P * (1.0 - math.sqrt(1.0 - math.exp(-2.0 * R)))


def R_x(P: float) -> float:
    return 0.5 * math.log(0.5 + 0.5 * math.sqrt(1.0 + 0.25 * P * P))


def R_crit(P: float) -> float:
    return 0.5 * math.log(0.5 + 0.25 * P + 0.5 * math.sqrt(1.0 + 0.25 * P * P))


def E_sp(R: float, P: float) -> float:
    s = math.exp(-R)
    c = math.sqrt(1.0 - s * s)
    G = 0.5 * (math.sqrt(P) * c + math.sqrt(P * c * c + 4.0))
    return 0.5 * P - 0.5 * math.sqrt(P) * G * c - math.log(G * s)


def R_0_closed(P: float) -> float:
    S = math.hypot(1.0, 0.5 * P)
    # Use P/4 - (S - 1)/2 = 0.5*(1 - 1/(S + P/2))? Better:
    # P/4 - (S - 1)/2 = 0.5*(1 + P/2 - S) = 0.5*(1 - (S - P/2)) = 0.5*(1 - 1/(S + P/2))
    return 0.5 * math.log(0.5 * (1.0 + S)) + 0.5 * (1.0 - 1.0 / (S + 0.5 * P))


def phi_old(F: float, R: float) -> float:
    return F * (F + R) / (3.0 * F + 4.0 * R)


def psi_universal(F: float, R: float) -> float:
    u = 2.0 * phi_old(F, R)
    if u >= 1.0:
        return math.inf
    return -0.5 * math.log(1.0 - u)


def F_star_universal(R: float) -> float:
    eta = 1.0 - math.exp(-2.0 * R)
    b = 3.0 * eta - 2.0 * R
    return 0.25 * (b + math.sqrt(b * b + 32.0 * R * eta))


def mu_P(F: float, R: float, P: float) -> float:
    d = 4.0 * F / P
    x_max = 4.0 * (F + R) / P
    if x_max <= 1.0:
        s_max = x_max * (2.0 - x_max)
    else:
        s_max = 1.0
    denom = 2.0 * s_max - d
    if denom <= 0.0:
        return math.inf
    return F * s_max / denom


def psi_P(F: float, R: float, P: float) -> float:
    m = mu_P(F, R, P)
    if m >= 1.0:
        return math.inf
    return -0.5 * math.log(1.0 - m)


def verify_rational_identities() -> int:
    """Exact rational checks of the spherical cap overlap identities."""
    count = 0
    # Test rational sin^2(theta) = s = x*(2 - x), d = 4F/P with 0 < d < x <= 1
    for P_num in (1, 2, 4, 9):
        P = Q(P_num)
        for F_num in range(1, 5):
            # Choose d = 4F/P < 1
            F = Q(F_num, 20) * P
            d = 4 * F / P
            assert 0 < d < 1
            for r_step in range(1, 6):
                x = d + Q(r_step, 10) * (1 - d)
                assert d < x <= 1
                R = P * (x - d) / 4
                s = x * (2 - x)
                ct = 1 - x
                cos_tmin = 1 - d

                # Identity 1: 1 + cos_tmin - 2*ct^2 == 2*s - d
                assert 1 + cos_tmin - 2 * ct * ct == 2 * s - d
                assert 2 * s - d > 0

                # Identity 2: at saddle point, cos^2(alpha) = (P/4 * s) / (1 + P/4 * s),
                # sin^2(alpha) = 1 / (1 + P/4 * s), cos^2(psi_min/2) = (2s - d)/(2s)
                c2_alpha = (P * s / 4) / (1 + P * s / 4)
                s2_alpha = 1 / (1 + P * s / 4)
                c2_psi_half = (2 * s - d) / (2 * s)
                ratio = (1 - c2_alpha / c2_psi_half) / s2_alpha
                expected = 1 - F * s / (2 * s - d)
                assert ratio == expected

                # Identity 3: F*s/(2s - d) > 2*F*(F+R)/(3F + 4R) > F/2 (for s < 2x)
                mu_exact = F * s / (2 * s - d)
                mu_univ = 2 * F * (F + R) / (3 * F + 4 * R)
                assert mu_exact > mu_univ
                assert mu_univ > F / 2
                count += 1
    return count


def verify_analytic_identities() -> None:
    """Verify R_0(P) four-way identity and (Y_parallel, rho) saddle-point identities."""
    max_r0_err = 0.0
    for P in [1e-3, 1e-2, 0.1, 0.5, 1.0, 2.0, 4.0, 16.0, 100.0, 1000.0, 1e4]:
        res = minimize_scalar(
            lambda t: 0.25 * P * (1.0 - t) - 0.5 * math.log(1.0 - t * t),
            bounds=(-1.0 + 1e-12, 1.0 - 1e-12),
            method="bounded",
            options={"xatol": 1e-12},
        )
        r0_opt = res.fun
        r0_ex = E_ex(R_x(P), P) + R_x(P)
        r0_sp = E_sp(R_crit(P), P) + R_crit(P)
        r0_cl = R_0_closed(P)
        err = max(abs(r0_opt - r0_cl), abs(r0_ex - r0_cl), abs(r0_sp - r0_cl))
        max_r0_err = max(max_r0_err, err)
        assert err < 1e-8, f"R_0 mismatch at P={P}: err={err}"

    # Verify (Y_parallel, rho) saddle-point identity for single pair
    max_pair_err = 0.0
    for P in [0.1, 1.0, 4.0, 16.0, 100.0]:
        for th in [0.05, 0.3, 0.8, 1.5, 2.5]:
            y0 = math.sqrt(P) * math.cos(0.5 * th) ** 2
            rho0 = math.sqrt(1.0 + 0.25 * P * math.sin(th) ** 2)
            exp_A = 0.5 * (y0 - math.sqrt(P)) ** 2 + 0.5 * (
                rho0 * rho0 - 1.0 - math.log(rho0 * rho0)
            )
            ca = math.tan(0.5 * th) * y0 / rho0
            sa = math.sqrt(1.0 - ca * ca)
            total = exp_A - math.log(sa)
            exact = 0.25 * P * (1.0 - math.cos(th))
            err = abs(total - exact)
            max_pair_err = max(max_pair_err, err)
            assert err < 1e-12, f"Pair saddle mismatch at P={P}, th={th}: {err}"

    # Verify (Y_parallel, rho) saddle-point identity for E_sp(R, P)
    max_sp_err = 0.0
    for P in [0.1, 1.0, 4.0, 16.0, 100.0]:
        C = 0.5 * math.log(1.0 + P)
        for frac in [0.1, 0.5, 0.9]:
            R = frac * C
            s = math.exp(-R)
            c = math.sqrt(1.0 - s * s)
            G = 0.5 * (math.sqrt(P) * c + math.sqrt(P * c * c + 4.0))
            y0 = G * c
            rho0 = G * s
            exp_A = 0.5 * (y0 - math.sqrt(P)) ** 2 + 0.5 * (
                rho0 * rho0 - 1.0 - math.log(rho0 * rho0)
            )
            exact = E_sp(R, P)
            err = abs(exp_A - exact)
            max_sp_err = max(max_sp_err, err)
            assert err < 1e-12, f"SP saddle mismatch at P={P}, R={R}: {err}"

    print(
        f"Analytic identities verified: max R_0 err={max_r0_err:.2e}, "
        f"max pair saddle err={max_pair_err:.2e}, max SP saddle err={max_sp_err:.2e}"
    )


def verify_dominance_and_monotonicity() -> None:
    """Check psi_P > psi > phi_old > F/4, F_*(R) < min((1+sqrt5)R, 2), and monotonicity."""
    for R in [1e-4, 1e-2, 0.1, 0.5, 1.0, 2.0, 5.0, 20.0]:
        fs = F_star_universal(R)
        assert fs < (1.0 + math.sqrt(5.0)) * R
        assert fs < 2.0
        assert abs(2.0 * phi_old(fs, R) - (1.0 - math.exp(-2.0 * R))) < 1e-12

    for P in [0.5, 2.0, 10.0, 100.0]:
        for R in [0.01, 0.1, 0.5, 2.0]:
            prev_val = -1e9
            for k in range(1, 100):
                F = 0.25 * P * (k / 100.0)
                po = phi_old(F, R)
                pu = psi_universal(F, R)
                pp = psi_P(F, R, P)
                assert po > 0.25 * F
                assert pu > po
                assert pp >= pu
                if 4.0 * (F + R) < P:
                    assert pp > pu or (math.isinf(pp) and math.isinf(pu))
                gap = max(0.0, R - pp) if math.isfinite(pp) else 0.0
                val = F - gap
                assert val >= prev_val - 1e-12
                prev_val = val
    print("Strict dominance and monotonicity checks passed.")


def compute_branch_coverage_table() -> None:
    """Compare certified sub-intervals of Gallager's expurgated branch (0, R_x(P)]."""
    # 1. Exact P_max where the ENTIRE expurgated branch (0, R_x(P)] is certified
    p_max_4R = brentq(lambda P: E_ex(R_x(P), P) - 4.0 * R_x(P), 0.5, 5.0)
    p_max_gold = brentq(
        lambda P: E_ex(R_x(P), P) - (1.0 + math.sqrt(5.0)) * R_x(P), 0.5, 5.0
    )
    p_max_univ = brentq(
        lambda P: E_ex(R_x(P), P) - F_star_universal(R_x(P)), 0.5, 5.0
    )
    p_max_curv = brentq(
        lambda P: psi_P(E_ex(R_x(P), P), R_x(P), P) - R_x(P)
        if math.isfinite(psi_P(E_ex(R_x(P), P), R_x(P), P))
        else 1.0,
        0.5,
        5.0,
    )
    print("\nMaximum SNR P where G^pm = F^pm is unconditionally certified on all of (0, R_x(P)]:")
    print(f"  2026-12-03 (F >= 4R)              : P <= {p_max_4R:.6f}")
    print(f"  2026-12-06 (F >= (1+sqrt5)R)      : P <= {p_max_gold:.6f}")
    print(f"  Ours (universal cone, psi >= R)   : P <= {p_max_univ:.6f}")
    print(f"  Ours (spherical curvature, psi_P) : P <= {p_max_curv:.6f}")

    # 2. Table of uncertified window width dR = R_x(P) - R_cert(P)
    print("\nUncertified expurgated-branch width dR = R_x(P) - R_cert(P) (in nats):")
    header = (
        f"{'P':>8} | {'R_x(P)':>7} | {'dR(4R)':>8} | {'dR(1+s5)':>8} | "
        f"{'dR(psi)':>8} | {'dR(psi_P)':>9} | {'F_cert(psi_P)':>13}"
    )
    print(header)
    print("-" * len(header))

    def cert_rate(P: float, cond_fn) -> float:
        rx = R_x(P)
        if cond_fn(rx, P) >= 0.0:
            return rx
        return brentq(lambda R: cond_fn(R, P), 1e-9, rx)

    c_4R = lambda R, P: E_ex(R, P) - 4.0 * R
    c_gold = lambda R, P: E_ex(R, P) - (1.0 + math.sqrt(5.0)) * R
    c_univ = lambda R, P: E_ex(R, P) - F_star_universal(R)
    c_curv = lambda R, P: (
        1.0
        if not math.isfinite(psi_P(E_ex(R, P), R, P))
        else psi_P(E_ex(R, P), R, P) - R
    )

    for P in [1.0, 2.0, 2.4, 4.0, 16.0, 100.0, 1000.0, 1e4, 1e6]:
        rx = R_x(P)
        r4 = cert_rate(P, c_4R)
        rg = cert_rate(P, c_gold)
        ru = cert_rate(P, c_univ)
        rp = cert_rate(P, c_curv)
        fp = E_ex(rp, P)
        # Verify universal ln(2) bound on uncertified width
        assert rx - ru <= math.log(2.0) + 1e-9
        assert rx - rp <= math.log(2.0) + 1e-9
        print(
            f"{P:8.1f} | {rx:7.4f} | {rx - r4:8.4f} | {rx - rg:8.4f} | "
            f"{rx - ru:8.4f} | {rx - rp:9.4f} | {fp:13.5f}"
        )


def verify_subcode_averaging_and_pd_bound() -> None:
    """Verify exact subcode averaging and positive-definite kernel lower bound on S(C)."""
    rng = np.random.default_rng(20261206)

    def pair_energy(V: np.ndarray, n: int, P: float) -> float:
        # V has shape (M, n) with unit-norm rows
        G = V @ V.T
        M = V.shape[0]
        sq_dist_over_8 = 0.25 * n * P * np.maximum(0.0, 1.0 - G)
        W = np.exp(-sq_dist_over_8)
        np.fill_diagonal(W, 0.0)
        return float(np.sum(W) / M)

    # 1. Exact subcode averaging over all subsets C_I of size M1 from M2
    n, P = 6, 3.0
    M2, M1 = 9, 4
    V = rng.normal(size=(M2, n))
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    S_full = pair_energy(V, n, P)
    subset_energies = [
        pair_energy(V[list(idx)], n, P) for idx in combinations(range(M2), M1)
    ]
    avg_sub = float(np.mean(subset_energies))
    expected_avg = ((M1 - 1) / (M2 - 1)) * S_full
    assert abs(avg_sub - expected_avg) < 1e-13
    assert min(subset_energies) <= expected_avg + 1e-14

    # 2. Exact positive-definite lower bound S(C) >= M * E[exp(-nP(1-T)/4)] - 1
    def unif_expectation(n_dim: int, P_val: float) -> float:
        # Density of T = <u, v> on S^{n-1} is proportional to (1 - t^2)^{(n-3)/2}
        log_norm = (
            0.5 * math.log(math.pi)
            + gammaln(0.5 * (n_dim - 1))
            - gammaln(0.5 * n_dim)
        )
        val, _ = quad(
            lambda t: math.exp(
                -0.25 * n_dim * P_val * (1.0 - t)
                + 0.5 * (n_dim - 3) * math.log(max(1e-300, 1.0 - t * t))
                - log_norm
            ),
            -1.0,
            1.0,
            epsabs=1e-12,
            epsrel=1e-12,
        )
        return val

    for n_dim in [4, 8, 12]:
        for P_val in [0.5, 2.0, 6.0]:
            eu = unif_expectation(n_dim, P_val)
            # Test cross-polytope (2n points), random codes of size 20 and 80
            cross = np.vstack([np.eye(n_dim), -np.eye(n_dim)])
            for M_code, V_code in [
                (2 * n_dim, cross),
                (20, rng.normal(size=(20, n_dim))),
                (80, rng.normal(size=(80, n_dim))),
            ]:
                V_code = V_code / np.linalg.norm(V_code, axis=1, keepdims=True)
                S_val = pair_energy(V_code, n_dim, P_val)
                lb = M_code * eu - 1.0
                assert S_val >= lb - 1e-12, (
                    f"PD lower bound violated: n={n_dim}, P={P_val}, M={M_code}: "
                    f"S={S_val}, lb={lb}"
                )
    print(
        f"Subcode averaging (exact diff={abs(avg_sub - expected_avg):.2e}) "
        "and positive-definite kernel lower bound verified."
    )


def main() -> None:
    n_rat = verify_rational_identities()
    print(f"{n_rat} exact rational geometry checks passed.")
    verify_analytic_identities()
    verify_dominance_and_monotonicity()
    compute_branch_coverage_table()
    verify_subcode_averaging_and_pd_bound()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
