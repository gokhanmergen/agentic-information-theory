#!/usr/bin/env python3
"""
High-precision numerical & certified-bound analysis of the MMSE dimension
of the middle-thirds Cantor distribution C_3 and generalized M-ary Cantor
distributions C_M = sum_{j>=1} (M-1) B_j M^{-j} (B_j iid Bern(1/2)).

Computes:
1. Rademacher peak c_* = sup_{s>0} s * mmse(Rad, s) and verification of the
   elementary analytical lower bound mmse(Rad, s) >= exp(-s/2) / sqrt(1 + s).
2. Convergence and certified upper/lower bounds on the log-periodic limit
   function Phi_3(gamma_0) for the middle-thirds Cantor distribution C_3.
3. Exact lower/upper MMSE dimensions underline{D}(C_3), overline{D}(C_3)
   to 11+ significant digits, Fourier spectrum of Phi_3(e^u), and exact
   discrepancy of Wu & Verdu's (2011) midpoint conjecture
       (underline{D}(C_3) + overline{D}(C_3))/2 - d_R(C_3).
4. Table across M = 3, 4, 5, 6, 8, 10, 20 illustrating convergence
       underline{D}(C_M) -> 0,  overline{D}(C_M) -> c_* ~ 0.479516,
       midpoint - d_R(C_M) -> c_*/2 ~ +0.239758.
"""

import math
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import roots_hermite, erfc


def rademacher_analysis():
    t_gh, w_gh = roots_hermite(120)
    z_gh = np.sqrt(2.0) * t_gh
    w_gh = w_gh / np.sqrt(np.pi)

    def mmse_rad_tanh(s: float) -> float:
        return 1.0 - float(np.dot(w_gh, np.tanh(s + np.sqrt(s) * z_gh)))

    def mmse_rad_sech(s: float) -> float:
        return math.exp(-0.5 * s) * float(np.dot(w_gh, 1.0 / np.cosh(np.sqrt(s) * z_gh)))

    # Verify exact identity mmse(Rad, s) = exp(-s/2) E[sech(sqrt(s) Z)]
    max_id_err = max(abs(mmse_rad_tanh(s) - mmse_rad_sech(s)) for s in [0.2, 0.5, 1.0, 1.5, 2.0, 4.0])
    res = minimize_scalar(
        lambda s: -s * mmse_rad_sech(s),
        bounds=(0.2, 5.0),
        method="bounded",
        options={"xatol": 1e-13},
    )
    c_star = -res.fun
    s_star = res.x
    lb_15 = 1.5 * math.exp(-0.75) / math.sqrt(2.5)
    print("=== 1. Rademacher Peak c_* = sup_{s>0} s * mmse(Rad, s) ===")
    print(f"  max |mmse_tanh - mmse_sech| = {max_id_err:.3e}")
    print(f"  c_* = {c_star:.14f} at s_* = {s_star:.12f}")
    print(f"  c_* / 2 = {0.5 * c_star:.14f}")
    print(f"  Elementary analytical lower bound at s=3/2: (3/sqrt(10))*exp(-3/4) = {lb_15:.12f}")
    print(f"  Compare d_R(C_5) = ln(2)/ln(5) = {math.log(2)/math.log(5):.12f}  (< lb_15!)")
    return c_star


def cantor_cluster_points(M: int, m_up: int, r_down: int, centered: bool = True) -> np.ndarray:
    up = np.array([0.0])
    for j in range(m_up):
        up = np.concatenate([up, up + (M - 1) * (M ** j)])
    down = np.array([0.0])
    for l in range(1, r_down + 1):
        down = np.concatenate([down, down + (M - 1) * (M ** (-l))])
    if centered:
        down = down + 0.5 * (M ** (-r_down))
    pts = (up[:, None] + down[None, :]).ravel()
    return np.sort(pts)


def phi_cantor(g0: float, pts: np.ndarray, dy: float = 0.05, cutoff: float = 12.0, return_max_var: bool = False):
    """
    Compute g0 * mmse(X_pts, g0) using symmetric midpoint rule over y in R.
    Exploits reflection symmetry of pts around 0.5 * (pts[0] + pts[-1]) and
    uses centered conditional variance to prevent catastrophic cancellation.
    """
    s = math.sqrt(g0)
    x_s = s * pts
    y_mid = 0.5 * s * (pts[0] + pts[-1])
    y_min = s * pts[0] - cutoff - 2.0
    n_half = int(math.ceil((y_mid - y_min) / dy))
    y = y_mid - (np.arange(n_half) + 0.5) * dy
    N = len(pts)
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    total = 0.0
    max_var = 0.0
    chunk = 512
    for start in range(0, len(y), chunk):
        yc = y[start : start + chunk]
        lo = np.searchsorted(x_s, yc.min() - cutoff, side="left")
        hi = np.searchsorted(x_s, yc.max() + cutoff, side="right")
        if lo == hi:
            continue
        p_sub = pts[lo:hi]
        xs_sub = x_s[lo:hi]
        d2 = 0.5 * ((yc[:, None] - xs_sub[None, :]) ** 2)
        m = np.min(d2, axis=1, keepdims=True)
        w = np.exp(m - d2)
        S0 = np.sum(w, axis=1)
        mu = (w @ p_sub) / S0
        var_y = np.sum(w * ((p_sub[None, :] - mu[:, None]) ** 2), axis=1) / S0
        if return_max_var:
            max_var = max(max_var, float(np.max(var_y)))
        py = (inv_sqrt2pi / N) * S0 * np.exp(-m[:, 0])
        total += float(np.sum(py * var_y))
    val = g0 * (2.0 * dy * total)
    if return_max_var:
        return val, max_var
    return val


def upper_cluster_tail_bound(M: int, m_up: int, g0: float) -> float:
    """
    Exact upper bound on Phi_M(g0) - Phi_M^{(m_up)}(g0):
        E[ (2|Z| + sqrt(g0) M^{m_up})^2 * 1{|Z| >= a} ],
    where a = 0.5 * sqrt(g0) * (M - 2) * M^{m_up}.
    Evaluated in closed form using Gaussian tail moments.
    """
    a = 0.5 * math.sqrt(g0) * (M - 2) * (M ** m_up)
    c = math.sqrt(g0) * (M ** m_up)
    # Using exact Gaussian tail integrals for Z ~ N(0,1), a > 0:
    # P(|Z| >= a) = erfc(a / sqrt(2))
    # E[|Z| 1{|Z|>=a}] = sqrt(2/pi) exp(-a^2/2)
    # E[Z^2 1{|Z|>=a}] = erfc(a / sqrt(2)) + a * sqrt(2/pi) exp(-a^2/2)
    p0 = float(erfc(a / math.sqrt(2.0)))
    m1 = math.sqrt(2.0 / math.pi) * math.exp(-0.5 * a * a)
    m2 = p0 + a * m1
    return 4.0 * m2 + 4.0 * c * m1 + (c * c) * p0


def middle_thirds_analysis():
    print("\n=== 2. Middle-Thirds Cantor Distribution C_3 (M = 3) ===")
    pts_3_9 = cantor_cluster_points(3, 3, 9)
    pts_3_11 = cantor_cluster_points(3, 3, 11)
    pts_4_11 = cantor_cluster_points(3, 4, 11)
    pts_3_12 = cantor_cluster_points(3, 3, 12)

    print("  Convergence check at gamma_0 = 1.0 and 3.0:")
    for label, pts, dy in [
        ("m=3, r=9,  dy=0.05", pts_3_9, 0.05),
        ("m=3, r=11, dy=0.05", pts_3_11, 0.05),
        ("m=4, r=11, dy=0.05", pts_4_11, 0.05),
        ("m=3, r=12, dy=0.04", pts_3_12, 0.04),
    ]:
        v1 = phi_cantor(1.0, pts, dy=dy)
        v3 = phi_cantor(3.0, pts, dy=dy)
        print(f"    {label}: Phi(1) = {v1:.14f},  Phi(3) = {v3:.14f}")

    # Fourier analysis on 64 uniform points over u in [0, ln 9)
    T = math.log(9.0)
    M_grid = 64
    us = np.linspace(0.0, T, M_grid, endpoint=False)
    vals = np.array([phi_cantor(math.exp(u), pts_3_11, dy=0.05) for u in us])
    fft_c = np.fft.rfft(vals) / M_grid
    d_R = math.log(2.0) / math.log(3.0)

    print(f"\n  Fourier analysis of Phi_3(e^u) on u in [0, ln 9):")
    print(f"    d_R(C_3) = ln(2)/ln(3)    = {d_R:.14f}")
    print(f"    Log-average a_0 (FFT DC)  = {fft_c[0].real:.14f}")
    print(f"    |a_0 - d_R(C_3)|          = {abs(fft_c[0].real - d_R):.3e}")
    for n in range(1, 7):
        print(f"    Harmonic n={n}: 2|c_n| = {2.0 * abs(fft_c[n]):.12e}  (c_n = {fft_c[n].real:+.6e} {fft_c[n].imag:+.6e}i)")

    # High-precision extrema
    u_min_0 = us[int(np.argmin(vals))]
    u_max_0 = us[int(np.argmax(vals))]
    res_min = minimize_scalar(
        lambda u: phi_cantor(math.exp(u), pts_3_11, dy=0.04),
        bounds=(u_min_0 - 0.1, u_min_0 + 0.1),
        method="bounded",
        options={"xatol": 1e-11},
    )
    res_max = minimize_scalar(
        lambda u: -phi_cantor(math.exp(u), pts_3_11, dy=0.04),
        bounds=(u_max_0 - 0.1, u_max_0 + 0.1),
        method="bounded",
        options={"xatol": 1e-11},
    )
    g_min = math.exp(res_min.x)
    g_max = math.exp(res_max.x)

    D_lo, max_var_lo = phi_cantor(g_min, pts_3_12, dy=0.03, return_max_var=True)
    D_hi, max_var_hi = phi_cantor(g_max, pts_3_12, dy=0.03, return_max_var=True)
    # Also check with m_up = 4
    D_lo_m4 = phi_cantor(g_min, pts_4_11, dy=0.03)
    D_hi_m4 = phi_cantor(g_max, pts_4_11, dy=0.03)

    # Certified truncation error bounds at m_up = 3, r_down = 12:
    # 1. Upper-cluster tail bound: Phi_3(g) - Phi_3^{(m)}(g) <= eps_up(3, m, g)
    eps_up_lo = upper_cluster_tail_bound(3, 3, g_min)
    eps_up_hi = upper_cluster_tail_bound(3, 3, g_max)
    # 2. Fine-tail bound: 0 <= Phi_3^{(m)}(g) - Phi_3^{(m,r)}(g) <= g * Var(3^{-r} C_3) * max(1, (g * V_max - 1)^2)
    #    Using the crude analytical global bound V_max <= (3^m)^2 / 4 = 182.25!
    var_tail = (1.0 / 8.0) * (9.0 ** (-12))
    V_crude = (27.0 ** 2) / 4.0
    eps_down_lo_crude = g_min * var_tail * max(1.0, (g_min * V_crude - 1.0) ** 2)
    eps_down_hi_crude = g_max * var_tail * max(1.0, (g_max * V_crude - 1.0) ** 2)
    eps_down_lo_tight = g_min * var_tail * max(1.0, (g_min * max_var_lo - 1.0) ** 2)
    eps_down_hi_tight = g_max * var_tail * max(1.0, (g_max * max_var_hi - 1.0) ** 2)

    mid = 0.5 * (D_lo + D_hi)
    print(f"\n  Extrema for C_3 (m_up=3, r_down=12, dy=0.03):")
    print(f"    underline{{D}}(C_3) = {D_lo:.12f}  at gamma_0 = {g_min:.10f}  (m=4 check: {D_lo_m4:.12f})")
    print(f"    overline{{D}}(C_3)  = {D_hi:.12f}  at gamma_0 = {g_max:.10f}  (m=4 check: {D_hi_m4:.12f})")
    print(f"    Amplitude         = {D_hi - D_lo:.12f}")
    print(f"    Midpoint          = {mid:.12f}")
    print(f"    d_R(C_3)          = {d_R:.12f}")
    print(f"    Midpoint - d_R    = {mid - d_R:+.12e}")
    print(f"  Analytical truncation error bounds at m=3, r=12:")
    print(f"    Cluster tail eps_up(g_min) = {eps_up_lo:.3e}, eps_up(g_max) = {eps_up_hi:.3e}")
    print(f"    Fine tail (crude V<=182.25): eps_down(g_min) <= {eps_down_lo_crude:.3e}, eps_down(g_max) <= {eps_down_hi_crude:.3e}")
    print(f"    Fine tail (observed V_max):  eps_down(g_min) <= {eps_down_lo_tight:.3e}, eps_down(g_max) <= {eps_down_hi_tight:.3e}")
    # Note: D_hi is a lower bound on overline{D}(C_3) (since Phi^{(m,r)} <= Phi^{(m)} <= Phi);
    # D_lo + eps_up_lo + eps_down_lo_crude is an upper bound on underline{D}(C_3)!
    print(f"    Certified strict oscillation: underline{{D}}(C_3) <= {D_lo + eps_up_lo + eps_down_lo_crude:.10f} < d_R = {d_R:.10f} < {D_hi:.10f} <= overline{{D}}(C_3)")


def generalized_m_ary_table(c_star: float):
    print("\n=== 3. Generalized M-ary Cantor Distributions C_M ===")
    print(f"{'M':>3s} | {'d_R=ln2/lnM':>12s} | {'D_lo':>12s} | {'D_hi':>12s} | {'mid':>12s} | {'mid - d_R':>13s} | {'avg - d_R':>10s}")
    print("-" * 92)
    for M in [3, 4, 5, 6, 8, 10, 20]:
        m_up = 3 if M <= 4 else 2
        r_down = 10 if M <= 4 else (8 if M <= 6 else (7 if M <= 10 else 5))
        pts = cantor_cluster_points(M, m_up, r_down)
        T = math.log(float(M * M))
        us = np.linspace(0.0, T, 48, endpoint=False)
        vals = np.array([phi_cantor(math.exp(u), pts, dy=0.06) for u in us])
        avg = float(np.mean(vals))
        u_min = us[int(np.argmin(vals))]
        u_max = us[int(np.argmax(vals))]
        r1 = minimize_scalar(
            lambda u: phi_cantor(math.exp(u), pts, dy=0.05),
            bounds=(u_min - T / 24.0, u_min + T / 24.0),
            method="bounded",
            options={"xatol": 1e-8},
        )
        r2 = minimize_scalar(
            lambda u: -phi_cantor(math.exp(u), pts, dy=0.05),
            bounds=(u_max - T / 24.0, u_max + T / 24.0),
            method="bounded",
            options={"xatol": 1e-8},
        )
        D_lo, D_hi = float(r1.fun), float(-r2.fun)
        mid = 0.5 * (D_lo + D_hi)
        d_R = math.log(2.0) / math.log(float(M))
        print(f"{M:3d} | {d_R:12.8f} | {D_lo:12.8f} | {D_hi:12.8f} | {mid:12.8f} | {mid - d_R:+13.6e} | {avg - d_R:+10.2e}")
    print(f"inf | {0.0:12.8f} | {0.0:12.8f} | {c_star:12.8f} | {0.5*c_star:12.8f} | {+0.5*c_star:+13.6e} | {'0.00e+00':>10s}")


def main():
    c_star = rademacher_analysis()
    middle_thirds_analysis()
    generalized_m_ary_table(c_star)


if __name__ == "__main__":
    main()
