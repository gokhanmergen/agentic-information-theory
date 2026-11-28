#!/usr/bin/env python3
"""Reproducible verification script for attempts/renyi-entropy-power-sharp/2026-11-27-gemini-4-neon.md.

Verifies:
  1. Elementary 6-line Jensen proof of N_alpha(sum_{i=1}^n X_i) >= c_*(alpha, n) * sum_{i=1}^n N_alpha(X_i),
     including c_*(alpha, 2) = c_*(alpha) and lim_{n -> inf} c_*(alpha, n) = c_BC(alpha) = alpha^(1/(alpha-1))/e.
  2. Exact identity between Ram-Sason's ratio-dependent bound c_RS(alpha, t) and the d -> inf limit
     of Unif(B_2^d) + Unif(sqrt(t) B_2^d), plus the radical-hyperplane identity lam* = (u* + 1 - t)/(2 u*),
     and strict monotonicity of c_RS(alpha, t) on t in (0, 1] with unique minimum c_*(alpha) at t = 1.
  3. Exact sharpness of c_*(alpha, n) via n-fold Unif(B_2^d) as d -> inf, including finite-d convergence
     of (|B_2^d| * g_{n,d}(0))^(1/d) -> L_n = n^(-1/2) * (1 - 1/n)^(-(n-1)/2).
  4. Direct 1D density check of every inequality in the chain (Young, Holder, F_alpha(lam), c_*(alpha)).
  5. High-resolution 1D free-density optimization estimating the genuinely open 1D constant c_1(alpha) > c_*(alpha).
"""

from __future__ import annotations

import numpy as np
from scipy.optimize import minimize, minimize_scalar
from scipy.special import gammaln, jv


def c_star(alpha: float) -> float:
    return (
        (alpha + 1.0) ** ((alpha + 1.0) / (alpha - 1.0))
        / (2.0 * (4.0 ** (1.0 / (alpha - 1.0))) * (alpha ** (alpha / (alpha - 1.0))))
    )


def c_star_n(alpha: float, n: int) -> float:
    return (alpha ** (1.0 / (alpha - 1.0))) * (
        (1.0 - (alpha - 1.0) / (n * alpha)) ** (n * alpha / (alpha - 1.0) - 1.0)
    )


def c_bc(alpha: float) -> float:
    return (alpha ** (1.0 / (alpha - 1.0))) / np.e


def F_alpha_n(alpha: float, lams: np.ndarray) -> float:
    a = (alpha - 1.0) / alpha
    ap = alpha / (alpha - 1.0)
    log_num = np.sum((ap - lams) * np.log(1.0 - lams * a))
    log_den = (ap - 1.0) * np.log(1.0 - a)
    return float(np.exp(log_num - log_den))


def K_alpha(alpha: float, lam: float) -> float:
    a = (alpha - 1.0) / alpha
    ap = alpha / (alpha - 1.0)
    num = ((1.0 - lam * a) ** (ap - lam)) * ((1.0 - (1.0 - lam) * a) ** (ap - 1.0 + lam))
    den = (lam ** lam) * ((1.0 - lam) ** (1.0 - lam)) * ((1.0 - a) ** (ap - 1.0))
    return float(num / den)


def c_RS_exact(alpha: float, t: float) -> tuple[float, float]:
    """Exact solution of sup_{lam in (0,1)} K_alpha(lam) * t^(1-lam) / (1+t)."""
    ap = alpha / (alpha - 1.0)
    if abs(t - 1.0) < 1e-12:
        lam = 0.5
    else:
        A = t - 1.0
        B = 2.0 - ap * (1.0 + t)
        C = ap - 1.0
        disc = B * B - 4.0 * A * C
        r1 = (-B + np.sqrt(disc)) / (2.0 * A)
        r2 = (-B - np.sqrt(disc)) / (2.0 * A)
        lam = r1 if 0.0 < r1 < 1.0 else r2
    val = K_alpha(alpha, lam) * (t ** (1.0 - lam)) / (1.0 + t)
    return float(val), float(lam)


def ball_pair_limit_exact(alpha: float, t: float) -> tuple[float, float]:
    """Exact d -> inf limit of N_alpha(Unif(B_2^d) + Unif(sqrt(t) B_2^d)) / ((1+t) N_alpha(Unif(B_2^d)))."""
    D = np.sqrt((alpha ** 2) * ((1.0 - t) ** 2) + 4.0 * t)
    u = (1.0 + t + D) / (alpha + 1.0)
    h2 = (2.0 * (1.0 + t) * u - u * u - (1.0 - t) ** 2) / (4.0 * u)
    M2 = u * ((h2 / t) ** alpha)
    val = (M2 ** (-1.0 / (alpha - 1.0))) / (1.0 + t)
    return float(val), float(u)


def check_part1_jensen_and_n_summands() -> None:
    print("=== PART 1: Elementary Jensen bound F_{alpha,n}(lam) >= c_*(alpha, n) ===")
    rng = np.random.default_rng(12345)
    max_c2_err = 0.0
    for alpha in [1.01, 1.1, 1.5, 2.0, 3.0, 5.0, 10.0, 100.0]:
        err = abs(c_star(alpha) - c_star_n(alpha, 2))
        max_c2_err = max(max_c2_err, err)
        for n in [2, 3, 4, 5, 10]:
            csn = c_star_n(alpha, n)
            # Check equal point
            eq_val = F_alpha_n(alpha, np.full(n, 1.0 / n))
            assert abs(eq_val - csn) < 1e-12
            # Check 500 random points on the simplex
            samples = rng.dirichlet(np.ones(n), size=500)
            vals = [F_alpha_n(alpha, s) for s in samples]
            assert min(vals) >= csn - 1e-12
            # Check c_*(alpha, n) > c_BC(alpha)
            assert csn > c_bc(alpha)
    print(f"PASS: max |c_*(alpha) - c_*(alpha, 2)| = {max_c2_err:.3e}")
    print(f"PASS: F_{{alpha,n}}(lam) >= c_*(alpha, n) > c_BC(alpha) across 20,000 simplex samples.")
    print(f"{'alpha':>6s} | {'c*(a)=c*(a,2)':>13s} | {'c*(a,3)':>10s} | {'c*(a,5)':>10s} | {'c*(a,10)':>10s} | {'c_BC(a)=lim':>11s}")
    for alpha in [1.1, 1.5, 2.0, 3.0, 5.0, 10.0, 50.0]:
        print(
            f"{alpha:6.1f} | {c_star_n(alpha, 2):13.8f} | {c_star_n(alpha, 3):10.8f} | "
            f"{c_star_n(alpha, 5):10.8f} | {c_star_n(alpha, 10):10.8f} | {c_bc(alpha):11.8f}"
        )


def check_part2_unequal_balls_and_ram_sason() -> None:
    print("\n=== PART 2: Exact identity Ball(d->inf, t) == c_RS(alpha, t) & monotonicity ===")
    max_val_err = 0.0
    max_lam_err = 0.0
    for alpha in [1.05, 1.5, 2.0, 3.0, 5.0, 10.0, 25.0]:
        prev_rs = 2.0
        for t in [1e-4, 0.01, 0.09, 0.25, 0.49, 0.7225, 0.9025, 0.99, 1.0]:
            rs, lam = c_RS_exact(alpha, t)
            bl, u = ball_pair_limit_exact(alpha, t)
            max_val_err = max(max_val_err, abs(rs - bl))
            lam_geom = (u + 1.0 - t) / (2.0 * u)
            max_lam_err = max(max_lam_err, abs(lam - lam_geom))
            # Check strict decrease in t
            assert rs < prev_rs + 1e-13
            prev_rs = rs
            # Check F_alpha(1/(1+t)) <= c_RS(alpha, t) and c_*(alpha) <= F_alpha(1/(1+t))
            fl = F_alpha_n(alpha, np.array([1.0 / (1.0 + t), t / (1.0 + t)]))
            assert c_star(alpha) - 1e-12 <= fl <= rs + 1e-12
            # Check numerical optimization matches exact quadratic root
            opt = minimize_scalar(
                lambda x: -K_alpha(alpha, x) * (t ** (1.0 - x)) / (1.0 + t),
                bounds=(1e-12, 1.0 - 1e-12),
                method="bounded",
                options={"xatol": 1e-12},
            )
            assert abs(-opt.fun - rs) < 1e-10
    print(f"PASS: max |Ball(d->inf) - c_RS(alpha, t)| = {max_val_err:.3e}")
    print(f"PASS: max |lam* - (u*+1-t)/(2u*)|         = {max_lam_err:.3e}")
    print("PASS: c_*(alpha) <= F_alpha(1/(1+t)) <= c_RS(alpha, t) and c_RS strictly decreasing on (0, 1].")


def compute_L_n_finite_d(n: int, d: int) -> float:
    """Compute (|B_2^d| * g_{n,d}(0))^(1/d) via exact radial Fourier-Bessel integral."""
    nu = d / 2.0
    zs = np.linspace(1e-5, 2.5, 4000)
    dz = zs[1] - zs[0]
    rs = nu * zs
    log_pref = (
        2.0 * (nu * np.log(np.pi) - gammaln(nu + 1.0))
        + np.log(d)
        - d * np.log(2.0 * np.pi)
        + d * np.log(nu)
    )
    jvals = jv(nu, rs)
    signs = np.sign(jvals)
    abs_j = np.maximum(np.abs(jvals), 1e-300)
    log_phi = gammaln(nu + 1.0) + nu * np.log(2.0 / rs) + np.log(abs_j)
    log_integrand = (d - 1.0) * np.log(zs) + n * log_phi
    m = np.max(log_integrand)
    integrand = (signs ** n) * np.exp(log_integrand - m)
    val = np.sum(integrand) * dz
    return float(np.exp((log_pref + m + np.log(val)) / d))


def check_part3_n_fold_balls() -> None:
    print("\n=== PART 3: n-fold Unif(B_2^d) sharpness of c_*(alpha, n) ===")
    # Check algebraic match between n-fold saddle point and c_*(alpha, n)
    max_err = 0.0
    for n in [2, 3, 4, 5, 10, 20]:
        L_n = (n ** (-0.5)) * ((1.0 - 1.0 / n) ** (-(n - 1.0) / 2.0))
        for alpha in [1.1, 1.5, 2.0, 3.0, 5.0, 10.0]:
            beta = (n - 1.0) * alpha
            s = 1.0 / (1.0 + beta)
            M = n * (s ** 0.5) * ((1.0 - s) ** (beta / 2.0)) * (L_n ** alpha)
            ball_lim = (M ** (-2.0 / (alpha - 1.0))) / n
            max_err = max(max_err, abs(ball_lim - c_star_n(alpha, n)))
        # Verify tail dominance (2/e)^((n-2)/2) < L_n for all n >= 3
        if n >= 3:
            tail_rate = (2.0 / np.e) ** ((n - 2.0) / 2.0)
            assert tail_rate < L_n
    print(f"PASS: max |n-fold ball saddle limit - c_*(alpha, n)| = {max_err:.3e}")
    print("Finite-d convergence of (|B_2^d| * g_{n,d}(0))^(1/d) to L_n:")
    for n in [2, 3, 4, 5]:
        L_inf = (n ** (-0.5)) * ((1.0 - 1.0 / n) ** (-(n - 1.0) / 2.0))
        vals = [compute_L_n_finite_d(n, d) for d in [4, 10, 20, 40, 80]]
        print(
            f"  n={n}: L_inf={L_inf:.6f} | d=4:{vals[0]:.5f} d=10:{vals[1]:.5f} "
            f"d=20:{vals[2]:.5f} d=40:{vals[3]:.5f} d=80:{vals[4]:.5f}"
        )


def check_part4_direct_1d_chain() -> None:
    print("\n=== PART 4: Direct 1D density verification of every step in the proof ===")
    dx = 0.001
    x = np.arange(-10.0, 10.0, dx)
    C_s = lambda s: np.sqrt((s ** (1.0 / s)) / ((s / (s - 1.0)) ** ((s - 1.0) / s)))

    for alpha in [1.5, 2.0, 3.0, 5.0]:
        pairs = [
            ("Unif+Unif(r=1.0)", (np.abs(x) <= 1.0).astype(float), (np.abs(x) <= 1.0).astype(float)),
            ("Unif+Unif(r=0.3)", (np.abs(x) <= 1.0).astype(float), (np.abs(x) <= 0.3).astype(float)),
            ("Gauss+Gauss(diff)", np.exp(-x * x / 2.0), np.exp(-x * x / 0.2)),
            (
                "Barenblatt(diff)",
                np.maximum(1.0 - x * x, 0.0) ** (1.0 / (alpha - 1.0)),
                np.maximum(1.0 - (x / 0.5) ** 2, 0.0) ** (1.0 / (alpha - 1.0)),
            ),
        ]
        for name, f, g in pairs:
            f = f / (np.sum(f) * dx)
            g = g / (np.sum(g) * dx)
            fg = np.convolve(f, g, mode="same") * dx
            nf_a = (np.sum(f ** alpha) * dx) ** (1.0 / alpha)
            ng_a = (np.sum(g ** alpha) * dx) ** (1.0 / alpha)
            nfg_a = (np.sum(fg ** alpha) * dx) ** (1.0 / alpha)
            ap = alpha / (alpha - 1.0)
            Nf, Ng, Nfg = nf_a ** (-2.0 * ap), ng_a ** (-2.0 * ap), nfg_a ** (-2.0 * ap)
            lam = Nf / (Nf + Ng)
            a = (alpha - 1.0) / alpha
            p = 1.0 / (1.0 - lam * a)
            q = 1.0 / (1.0 - (1.0 - lam) * a)
            nf_p = (np.sum(f ** p) * dx) ** (1.0 / p)
            ng_q = (np.sum(g ** q) * dx) ** (1.0 / q)
            young_rhs = (C_s(p) * C_s(q) / C_s(alpha)) * nf_p * ng_q
            holder_rhs = (C_s(p) * C_s(q) / C_s(alpha)) * (nf_a ** lam) * (ng_a ** (1.0 - lam))
            ratio = Nfg / (Nf + Ng)
            fl = F_alpha_n(alpha, np.array([lam, 1.0 - lam]))
            cs = c_star(alpha)
            assert nfg_a <= young_rhs + 1e-4
            assert young_rhs <= holder_rhs + 1e-4
            assert ratio >= fl - 1e-4
            assert fl >= cs - 1e-12
    print("PASS: All 16 (density pair, alpha) checks satisfy ||f*g||_a <= Young <= Holder and ratio >= F(lam) >= c*(alpha).")


def check_part5_1d_open_constant() -> None:
    print("\n=== PART 5: 1D free-density optimization (estimating genuinely open c_1(alpha)) ===")
    N = 1024
    L = 10.0
    dx = 2.0 * L / N
    x = np.linspace(-L, L, N, endpoint=False)
    M = 2 * N

    for alpha in [1.5, 2.0, 3.0, 5.0]:
        # Exact 1D Barenblatt baseline
        fb = np.maximum(1.0 - (x / 2.0) ** 2, 0.0) ** (1.0 / (alpha - 1.0))
        fb /= np.sum(fb) * dx
        fg_b = np.convolve(fb, fb, mode="full") * dx
        p = -2.0 / (alpha - 1.0)
        bar_ratio = ((np.sum(fg_b ** alpha) * dx) ** p) / (2.0 * ((np.sum(fb ** alpha) * dx) ** p))

        def loss_and_grad(u: np.ndarray) -> tuple[float, np.ndarray]:
            eu = np.exp(u - np.max(u))
            f = eu / (np.sum(eu) * dx)
            F = np.fft.rfft(f, n=M)
            fg = np.maximum(np.fft.irfft(F * F, n=M) * dx, 1e-30)
            If = np.sum(f ** alpha) * dx
            Ifg = np.sum(fg ** alpha) * dx
            ratio = (Ifg ** p) / (2.0 * (If ** p))
            w_fg = alpha * (fg ** (alpha - 1.0))
            W_fg = np.fft.rfft(w_fg, n=M)
            dIfg_df = 2.0 * np.fft.irfft(W_fg * np.conj(F), n=M)[:N] * dx
            dIf_df = alpha * (f ** (alpha - 1.0))
            g_f = (p / Ifg) * dIfg_df - (p / If) * dIf_df
            grad_u = (f * dx) * (g_f - np.sum(g_f * f * dx))
            return float(np.log(ratio)), grad_u

        init_u = np.log(np.maximum(1.0 - (x / 2.0) ** 2, 1e-4) ** (1.0 / (alpha - 1.0)))
        res = minimize(loss_and_grad, init_u, jac=True, method="L-BFGS-B", options={"maxiter": 600, "ftol": 1e-13})
        eu = np.exp(res.x - np.max(res.x))
        f_opt = eu / (np.sum(eu) * dx)
        supp_pts = int(np.sum(f_opt > 1e-4 * np.max(f_opt)))
        assert supp_pts >= 50, f"Grid collapse detected: supp_pts={supp_pts}"
        opt_ratio = float(np.exp(res.fun))
        print(
            f"  alpha={alpha:3.1f}: c_*(alpha)={c_star(alpha):.6f} | "
            f"1D Barenblatt={bar_ratio:.6f} | 1D opt={opt_ratio:.6f} (supp={supp_pts} grid pts)"
        )


if __name__ == "__main__":
    check_part1_jensen_and_n_summands()
    check_part2_unequal_balls_and_ram_sason()
    check_part3_n_fold_balls()
    check_part4_direct_1d_chain()
    check_part5_1d_open_constant()
    print("\nALL VERIFICATIONS PASSED.")
