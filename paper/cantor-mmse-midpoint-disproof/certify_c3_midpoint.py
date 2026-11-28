#!/usr/bin/env python3
"""
Rigorous interval-arithmetic certification of the refutation of Wu & Verdu's (2011)
midpoint conjecture for the classical middle-thirds Cantor distribution C_3:

    (underline{D}(C_3) + overline{D}(C_3)) / 2  >  d_R(C_3) = ln(2) / ln(3),

together with certified strict oscillation underline{D}(C_3) < d_R(C_3) < overline{D}(C_3)
and high-precision plotting data for M = 3..25.

Methodology (100% validated interval arithmetic via mpmath.iv):
1. Genie conditioning yields the exact pointwise lower bound
       Phi_3(gamma) >= Phi_3^{(m, r)}(gamma) = gamma * mmse(X_{m, r}, gamma)
   for every m >= 1, r >= 0, and gamma > 0 (zero truncation error).
2. For each rational gamma = p/q, we lower-bound mmse(X_{m,r}, gamma) = int f(y) dy
   on a finite half-line [y_mid - K h, y_mid] using exact reflection symmetry around
   y_mid = (3^m / 2) sqrt(gamma), nonnegativity f(y) >= 0, and the exact C^2 midpoint
   quadrature identity:
       int_{y_k}^{y_{k+1}} f(y) dy = h f(y_c) + (h^3 / 24) f''(xi_k),
   with f''(y) evaluated in closed form via posterior cumulants in outward-rounded
   interval arithmetic (mpmath.iv).
3. At a single rational peak point gamma_max = 11412365 / 10000000, this certifies
       overline{D}(C_3) >= Phi_3^{(2, 5)}(gamma_max) >= L_hi.
4. Across the entire period [1, 9], we construct an exact dyadic-rational partition
   1 = g_0 < g_1 < ... < g_M = 9 and combine the certified lower bound on
   v_j = Phi_3^{(m_j, r_j)}(g_j) with the exact scalar single-crossing inequality
       Phi_3(gamma) >= v_j / (v_j + (g_j / g_{j-1}) * (1 - v_j))
   valid for all gamma in [g_{j-1}, g_j], yielding a global certified lower bound
       underline{D}(C_3) = inf_{gamma in [1, 9]} Phi_3(gamma) >= L_lo.
5. Finally, we verify in mpmath.iv that (L_lo + L_hi) / 2 - ln(2) / ln(3) > 0.
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
import math
import os
import time
import numpy as np
from mpmath import iv
from scipy.optimize import minimize_scalar
from scipy.special import erfc


def cantor_cluster_points_int(M: int, m_up: int, r_down: int):
    """Exact integer numerators for centered X_{m, r} with common denominator 2 * M^r."""
    scale_den = 2 * (M ** r_down)
    up = [0]
    for j in range(m_up):
        step = (M - 1) * (M ** j) * scale_den
        up = up + [u + step for u in up]
    down = [1]  # represents 1 / (2 * M^r) centering shift
    for l in range(1, r_down + 1):
        step = (M - 1) * (M ** (r_down - l)) * 2
        down = down + [d + step for d in down]
    pts = sorted(u + d for u in up for d in down)
    return pts, scale_den


def cantor_cluster_points_float(M: int, m_up: int, r_down: int) -> np.ndarray:
    up = np.array([0.0])
    for j in range(m_up):
        up = np.concatenate([up, up + (M - 1) * (M ** j)])
    down = np.array([0.0])
    for l in range(1, r_down + 1):
        down = np.concatenate([down, down + (M - 1) * (M ** (-l))])
    down = down + 0.5 * (M ** (-r_down))
    return np.sort((up[:, None] + down[None, :]).ravel())


def phi_float_fast(g0: float, pts: np.ndarray, dy: float = 0.05, cutoff: float = 12.0) -> float:
    s = math.sqrt(g0)
    x_s = s * pts
    y_mid = 0.5 * s * (pts[0] + pts[-1])
    y_min = s * pts[0] - cutoff - 2.0
    n_half = int(math.ceil((y_mid - y_min) / dy))
    y = y_mid - (np.arange(n_half) + 0.5) * dy
    N = len(pts)
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    total = 0.0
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
        py = (inv_sqrt2pi / N) * S0 * np.exp(-m[:, 0])
        total += float(np.sum(py * var_y))
    return g0 * (2.0 * dy * total)


def certify_phi_lower_worker(args):
    """
    Worker: compute a 100% rigorous mpmath.iv lower bound on Phi_3^{(m, r)}(g_num / g_den).
    Returns (index, a_num, a_den, b_num, b_den, lb_v_str, lb_interval_str).
    """
    idx, a_num, a_den, b_num, b_den, m_up, r_down, h_den, L_pad, dps = args
    iv.dps = dps
    pts_int, scale_den = cantor_cluster_points_int(3, m_up, r_down)
    N = len(pts_int)
    pts_iv = [iv.mpf(k) / iv.mpf(scale_den) for k in pts_int]
    half = iv.mpf(1) / iv.mpf(2)

    g = iv.mpf(b_num) / iv.mpf(b_den)
    s = iv.sqrt(g)
    xs = [s * a for a in pts_iv]
    xs_f = [float(x.a) for x in xs]
    # Exact center of symmetry: (3^m_up) / 2
    y_mid = (iv.mpf(3 ** m_up) / iv.mpf(2)) * s
    h = iv.mpf(1) / iv.mpf(h_den)
    K = int(math.ceil((float(y_mid.b) + L_pad) * h_den))
    inv_sqrt2pi_N = iv.mpf(1) / (iv.sqrt(iv.mpf(2) * iv.pi) * iv.mpf(N))
    h3_24 = (h ** 3) / iv.mpf(24)
    tiny_w = iv.mpf([0, iv.mpf(2) ** (-57)])  # exact: exp(-40) < 2^{-57}
    neg40 = -40.0

    total_lo = iv.mpf(0)
    for k in range(K):
        y_hi = y_mid - iv.mpf(k) * h
        y_lo = y_mid - iv.mpf(k + 1) * h
        y_c = y_mid - (iv.mpf(k) + half) * h
        y_I = iv.mpf([y_lo.a, y_hi.b])

        y_cf = float(y_c.a)
        m0 = min(0.5 * (y_cf - xf) ** 2 for xf in xs_f)
        m0_iv = iv.mpf(m0)

        w_c = []
        w_I = []
        for i in range(N):
            uc = m0_iv - half * ((y_c - xs[i]) ** 2)
            w_c.append(tiny_w if float(uc.b) < neg40 else iv.exp(uc))
            uI = m0_iv - half * ((y_I - xs[i]) ** 2)
            w_I.append(tiny_w if float(uI.b) < neg40 else iv.exp(uI))

        S0_c = sum(w_c)
        mu_c = sum(w_c[i] * pts_iv[i] for i in range(N)) / S0_c
        k2_c = sum(w_c[i] * ((pts_iv[i] - mu_c) ** 2) for i in range(N)) / S0_c
        f_c = inv_sqrt2pi_N * iv.exp(-m0_iv) * S0_c * k2_c

        S0_I = sum(w_I)
        py_I = inv_sqrt2pi_N * iv.exp(-m0_iv) * S0_I
        mu_I = sum(w_I[i] * pts_iv[i] for i in range(N)) / S0_I
        da_I = [pts_iv[i] - mu_I for i in range(N)]
        k2_I = sum(w_I[i] * (da_I[i] ** 2) for i in range(N)) / S0_I
        k3_I = sum(w_I[i] * (da_I[i] ** 3) for i in range(N)) / S0_I
        m4_I = sum(w_I[i] * (da_I[i] ** 4) for i in range(N)) / S0_I
        k4_I = m4_I - iv.mpf(3) * (k2_I ** 2)
        Zb_I = s * mu_I - y_I
        fpp_I = py_I * (
            (Zb_I ** 2 + g * k2_I - iv.mpf(1)) * k2_I
            + iv.mpf(2) * s * Zb_I * k3_I
            + g * k4_I
        )

        cell = h * f_c + h3_24 * fpp_I
        if cell.a > 0:
            total_lo += iv.mpf(cell.a)

    v_b = iv.mpf(2) * g * total_lo
    v_b_lo = iv.mpf(v_b.a)

    # Single-crossing lower bound across [a, b]:
    # Since v -> v / (v + r*(1-v)) is strictly increasing on (0, 1] for r = b/a >= 1,
    # substituting v_b_lo <= Phi(b) gives a certified lower bound on inf_{[a,b]} Phi_3.
    if a_num == b_num and a_den == b_den:
        lb_int = v_b_lo
    else:
        ratio = (iv.mpf(b_num) * iv.mpf(a_den)) / (iv.mpf(b_den) * iv.mpf(a_num))
        lb_int = v_b_lo / (v_b_lo + ratio * (iv.mpf(1) - v_b_lo))

    return (idx, a_num, a_den, b_num, b_den, float(v_b_lo.a), float(lb_int.a), str(v_b_lo.a), str(lb_int.a))


def certify_phi_upper_single(g_num: int, g_den: int, m_up: int = 2, r_down: int = 6, h_den: int = 40, L_pad: float = 6.0, dps: int = 20):
    """
    100% rigorous mpmath.iv UPPER bound on Phi_3(g_num / g_den):
      Phi_3(g) <= Phi_3^{(m,r)}(g) + eps_up(3, m, g) + eps_down(3, m, r, g).
    And Phi_3^{(m,r)}(g) = 2 g (int_{y_mid - K h}^{y_mid} f(y) dy + int_{-inf}^{y_mid - K h} f(y) dy).
    For the far tail y <= y_mid - K h <= -L_pad (since pts >= 0), Var(A|Y=y) <= (3^m)^2 / 4,
    and int_{-inf}^{-L} p_Y(y) dy = P(sqrt(g) A + Z <= -L) <= P(Z <= -L) = 0.5 * erfc(L/sqrt(2)) <= exp(-L^2/2).
    """
    iv.dps = dps
    pts_int, scale_den = cantor_cluster_points_int(3, m_up, r_down)
    N = len(pts_int)
    pts_iv = [iv.mpf(k) / iv.mpf(scale_den) for k in pts_int]
    half = iv.mpf(1) / iv.mpf(2)

    g = iv.mpf(g_num) / iv.mpf(g_den)
    s = iv.sqrt(g)
    xs = [s * a for a in pts_iv]
    xs_f = [float(x.a) for x in xs]
    M_m = iv.mpf(3 ** m_up)
    y_mid = (M_m / iv.mpf(2)) * s
    h = iv.mpf(1) / iv.mpf(h_den)
    K = int(math.ceil((float(y_mid.b) + L_pad) * h_den))
    inv_sqrt2pi_N = iv.mpf(1) / (iv.sqrt(iv.mpf(2) * iv.pi) * iv.mpf(N))
    h3_24 = (h ** 3) / iv.mpf(24)

    total_hi = iv.mpf(0)
    for k in range(K):
        y_hi = y_mid - iv.mpf(k) * h
        y_lo = y_mid - iv.mpf(k + 1) * h
        y_c = y_mid - (iv.mpf(k) + half) * h
        y_I = iv.mpf([y_lo.a, y_hi.b])

        y_cf = float(y_c.a)
        m0 = min(0.5 * (y_cf - xf) ** 2 for xf in xs_f)
        m0_iv = iv.mpf(m0)

        w_c = [iv.exp(m0_iv - half * ((y_c - xs[i]) ** 2)) for i in range(N)]
        S0_c = sum(w_c)
        mu_c = sum(w_c[i] * pts_iv[i] for i in range(N)) / S0_c
        k2_c = sum(w_c[i] * ((pts_iv[i] - mu_c) ** 2) for i in range(N)) / S0_c
        f_c = inv_sqrt2pi_N * iv.exp(-m0_iv) * S0_c * k2_c

        w_I = [iv.exp(m0_iv - half * ((y_I - xs[i]) ** 2)) for i in range(N)]
        S0_I = sum(w_I)
        py_I = inv_sqrt2pi_N * iv.exp(-m0_iv) * S0_I
        mu_I = sum(w_I[i] * pts_iv[i] for i in range(N)) / S0_I
        da_I = [pts_iv[i] - mu_I for i in range(N)]
        k2_I = sum(w_I[i] * (da_I[i] ** 2) for i in range(N)) / S0_I
        k3_I = sum(w_I[i] * (da_I[i] ** 3) for i in range(N)) / S0_I
        m4_I = sum(w_I[i] * (da_I[i] ** 4) for i in range(N)) / S0_I
        k4_I = m4_I - iv.mpf(3) * (k2_I ** 2)
        Zb_I = s * mu_I - y_I
        fpp_I = py_I * (
            (Zb_I ** 2 + g * k2_I - iv.mpf(1)) * k2_I
            + iv.mpf(2) * s * Zb_I * k3_I
            + g * k4_I
        )
        cell = h * f_c + h3_24 * fpp_I
        total_hi += iv.mpf(cell.b)

    # Rigorous far-tail upper bound: y_mid - K*h <= -L_pad, and A >= 0 => P(sA+Z <= -L) <= exp(-L^2/2)
    L_eff = iv.mpf(K) * h - y_mid
    assert L_eff.a > 0
    V_crude = (M_m ** 2) / iv.mpf(4)
    tail_int = V_crude * iv.exp(-half * (L_eff ** 2))
    phi_mr_hi = iv.mpf(2) * g * (total_hi + tail_int)

    # Analytical cluster truncation bound eps_up (using erfc(a/sqrt2) <= exp(-a^2/2))
    a_thr = half * s * M_m  # since M - 2 = 1 for M = 3
    c_val = s * M_m
    exp_a = iv.exp(-half * (a_thr ** 2))
    p0_hi = exp_a  # exact Chernoff bound P(|Z|>=a) <= 2*0.5*exp(-a^2/2) = exp(-a^2/2) for a >= 1
    m1_hi = iv.sqrt(iv.mpf(2) / iv.pi) * exp_a
    m2_hi = p0_hi + a_thr * m1_hi
    eps_up = iv.mpf(4) * m2_hi + iv.mpf(4) * c_val * m1_hi + (c_val ** 2) * p0_hi

    # Analytical fine-tail bound eps_down (crude Popoviciu V_max <= 3^{2m}/4)
    var_delta = (iv.mpf(1) / iv.mpf(8)) * (iv.mpf(9) ** (-r_down))
    factor_hi = max(iv.mpf(1).b, ((g * V_crude - iv.mpf(1)) ** 2).b)
    eps_down = g * var_delta * iv.mpf(factor_hi)

    total_upper = phi_mr_hi + eps_up + eps_down
    return float(total_upper.b), float(phi_mr_hi.b), float(eps_up.b), float(eps_down.b)


def build_exact_rational_partition(target_lo: float):
    """
    Build an exact dyadic-rational partition 1 = g_0 < g_1 < ... < g_M = 9
    such that at every subinterval [a, b], fast float evaluation predicts
    single-crossing lb > target_lo (with small headroom for certified quadrature).
    Uses coarser (m, r, h) away from the minimum for speed!
    """
    pts24 = cantor_cluster_points_float(3, 2, 4)
    pts25 = cantor_cluster_points_float(3, 2, 5)
    pts14 = cantor_cluster_points_float(3, 1, 4)

    stack = [(Fraction(1, 1), Fraction(9, 1))]
    intervals = []
    while stack:
        a, b = stack.pop()
        bf = float(b)
        af = float(a)
        # First try cheap m=1, r=4 (N=32) if far from minimum
        v14 = phi_float_fast(bf, pts14, dy=0.05)
        lb14 = v14 / (v14 + (bf / af) * (1.0 - v14))
        if lb14 > target_lo + 4.0e-4:
            intervals.append((a, b, 1, 4, 25))
            continue
        # Use m=2, r=4 (N=64): achieves 0.6210885 at g_min, plenty above thresh=0.6209975!
        v24 = phi_float_fast(bf, pts24, dy=0.05)
        lb24 = v24 / (v24 + (bf / af) * (1.0 - v24))
        if lb24 > target_lo + 1.5e-4:
            intervals.append((a, b, 2, 4, 32))
            continue
        if lb24 > target_lo + 4.0e-5:
            intervals.append((a, b, 2, 4, 48))
            continue
        if lb24 > target_lo + 2.2e-5:
            intervals.append((a, b, 2, 4, 56))
            continue
        mid = (a + b) / 2
        stack.append((mid, b))
        stack.append((a, mid))

    intervals.sort(key=lambda x: x[0])
    # Verify exact gap-free tiling of [1, 9]
    assert intervals[0][0] == Fraction(1, 1)
    assert intervals[-1][1] == Fraction(9, 1)
    for i in range(len(intervals) - 1):
        assert intervals[i][1] == intervals[i + 1][0], "Gap in rational partition!"
    return intervals


def generate_plot_data():
    """Generate high-precision curves for TikZ/pgfplots figures."""
    print("\n=== Generating high-precision plot data (Phi_3 curve & M=3..25 table) ===")
    pts3_11 = cantor_cluster_points_float(3, 3, 11)
    T3 = math.log(9.0)
    # 65 points over log_9(gamma_0) in [0, 1]
    t_grid = np.linspace(0.0, 1.0, 65)
    phi3_curve = []
    for t in t_grid:
        g0 = 9.0 ** t
        val = phi_float_fast(g0, pts3_11, dy=0.04)
        phi3_curve.append({"t": float(t), "gamma0": float(g0), "phi3": float(val)})

    # M = 3..25 summary
    m_table = []
    for M in range(3, 26):
        m_up = 3 if M <= 4 else 2
        r_down = 10 if M <= 4 else (8 if M <= 6 else (7 if M <= 10 else 5))
        pts = cantor_cluster_points_float(M, m_up, r_down)
        T = math.log(float(M * M))
        us = np.linspace(0.0, T, 48, endpoint=False)
        vals = np.array([phi_float_fast(math.exp(u), pts, dy=0.05) for u in us])
        u_min = us[int(np.argmin(vals))]
        u_max = us[int(np.argmax(vals))]
        r1 = minimize_scalar(
            lambda u: phi_float_fast(math.exp(u), pts, dy=0.05),
            bounds=(u_min - T / 24.0, u_min + T / 24.0),
            method="bounded",
            options={"xatol": 1e-8},
        )
        r2 = minimize_scalar(
            lambda u: -phi_float_fast(math.exp(u), pts, dy=0.05),
            bounds=(u_max - T / 24.0, u_max + T / 24.0),
            method="bounded",
            options={"xatol": 1e-8},
        )
        D_lo, D_hi = float(r1.fun), float(-r2.fun)
        mid = 0.5 * (D_lo + D_hi)
        d_R = math.log(2.0) / math.log(float(M))
        m_table.append({
            "M": M,
            "d_R": d_R,
            "D_lo": D_lo,
            "D_hi": D_hi,
            "mid": mid,
            "diff": mid - d_R,
        })
        print(f"  M={M:2d}: d_R={d_R:.8f}, D_lo={D_lo:.8f}, D_hi={D_hi:.8f}, mid-d_R={mid - d_R:+.6e}")

    return {"phi3_curve": phi3_curve, "m_table": m_table}


def main():
    t_start = time.time()
    iv.dps = 25
    d_R_iv = iv.log(iv.mpf(2)) / iv.log(iv.mpf(3))
    print(f"Target d_R(C_3) = ln(2)/ln(3) in [{float(d_R_iv.a):.15f}, {float(d_R_iv.b):.15f}]")

    # Step 1: Certify lower bound on overline{D}(C_3) at gamma_max = 11412365 / 10000000
    print("\n=== Step 1: Certifying lower bound on overline{D}(C_3) at gamma_max ===")
    res_hi = certify_phi_lower_worker((0, 11412365, 10000000, 11412365, 10000000, 2, 5, 70, 5.5, 18))
    L_hi_iv = iv.mpf(res_hi[7])
    print(f"  Certified overline{{D}}(C_3) >= Phi_3^(2,5)(1.1412365) >= {float(L_hi_iv.a):.12f}")

    # Step 2: Certify strict oscillation upper bound on underline{D}(C_3) at gamma_min = 34851219 / 10000000
    print("\n=== Step 2: Certifying upper bound on underline{D}(C_3) at gamma_min ===")
    U_lo, phi_mr_hi, eps_up, eps_down = certify_phi_upper_single(34851219, 10000000, m_up=2, r_down=7, h_den=40, L_pad=6.0, dps=18)
    print(f"  Certified underline{{D}}(C_3) <= {U_lo:.10f}  (phi_mr_hi={phi_mr_hi:.10f}, eps_up={eps_up:.2e}, eps_down={eps_down:.2e})")
    assert U_lo < float(d_R_iv.a) < float(L_hi_iv.a), "Strict oscillation certification failed!"

    # Step 3: Build exact dyadic-rational cover of [1, 9] and certify global lower bound on underline{D}(C_3)
    thresh = 2.0 * float(d_R_iv.b) - float(L_hi_iv.a)
    # Require a healthy positive margin above thresh
    target_lo = thresh + 1.2e-5
    print(f"\n=== Step 3: Building exact rational partition of [1, 9] (need lb > {thresh:.10f}) ===", flush=True)
    intervals = build_exact_rational_partition(target_lo)
    counts = {}
    for _, _, m_u, r_d, hd in intervals:
        counts[(m_u, r_d, hd)] = counts.get((m_u, r_d, hd), 0) + 1
    print(f"  Total exact dyadic-rational subintervals covering [1, 9]: {len(intervals)}", flush=True)
    print(f"  Breakdown by (m, r, h_den): {counts}", flush=True)

    tasks = [
        (i, a.numerator, a.denominator, b.numerator, b.denominator, m_u, r_d, hd, 5.0, 15)
        for i, (a, b, m_u, r_d, hd) in enumerate(intervals)
    ]

    t_par = time.time()
    n_workers = min(os.cpu_count() or 4, 10)
    results = []
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for done_cnt, res in enumerate(ex.map(certify_phi_lower_worker, tasks, chunksize=4), 1):
            results.append(res)
            if done_cnt % 100 == 0 or done_cnt == len(tasks):
                print(f"    Certified {done_cnt}/{len(tasks)} subintervals ({time.time() - t_par:.1f}s)", flush=True)
    dt_par = time.time() - t_par

    # Re-verify gap-free tiling and extract minimum certified lower bound across [1, 9]
    results.sort(key=lambda r: r[0])
    min_lb_res = min(results, key=lambda r: r[6])
    L_lo_iv = iv.mpf(min_lb_res[8])
    mid_lo_iv = (L_lo_iv + L_hi_iv) / iv.mpf(2)
    gap_iv = mid_lo_iv - d_R_iv

    print(f"\n=== CERTIFIED RESULTS FOR MIDDLE-THIRDS CANTOR DISTRIBUTION C_3 ({dt_par:.1f}s parallel) ===")
    print(f"  Global certified lower bound on underline{{D}}(C_3) over [1, 9]: {float(L_lo_iv.a):.12f}")
    print(f"    (attained on [{min_lb_res[1]}/{min_lb_res[2]}, {min_lb_res[3]}/{min_lb_res[4]}])")
    print(f"  Certified upper bound on underline{{D}}(C_3):                    {U_lo:.12f}")
    print(f"  Certified lower bound on overline{{D}}(C_3):                     {float(L_hi_iv.a):.12f}")
    print(f"  Certified midpoint lower bound (L_lo + L_hi)/2:                {float(mid_lo_iv.a):.12f}")
    print(f"  Exact information dimension d_R(C_3) = ln(2)/ln(3):            {float(d_R_iv.b):.12f}")
    print(f"  CERTIFIED POSITIVE GAP (mid - d_R) >=                          {float(gap_iv.a):+.12e}")
    assert gap_iv.a > 0, "Certified midpoint gap is not strictly positive!"
    print("  *** STATUS: WU-VERDU (2011) MIDPOINT CONJECTURE CERTIFIED FALSE AT M = 3! ***")

    # Step 4: Generate plot data & save JSON certificate summary
    plot_data = generate_plot_data()
    cert_summary = {
        "d_R_C3": [str(d_R_iv.a), str(d_R_iv.b)],
        "L_hi": str(L_hi_iv.a),
        "L_lo": str(L_lo_iv.a),
        "U_lo": U_lo,
        "mid_lo": str(mid_lo_iv.a),
        "gap_lo": str(gap_iv.a),
        "n_subintervals": len(intervals),
        "breakdown": {f"m={k[0]},r={k[1]},h=1/{k[2]}": v for k, v in sorted(counts.items())},
        "worst_subinterval": f"[{min_lb_res[1]}/{min_lb_res[2]}, {min_lb_res[3]}/{min_lb_res[4]}]",
        "parallel_seconds": dt_par,
        "total_seconds": time.time() - t_start,
        "plot_data": plot_data,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certification_data.json")
    with open(out_path, "w") as f:
        json.dump(cert_summary, f, indent=2)
    print(f"\nSaved certification summary & plot data to {out_path} (total {time.time() - t_start:.1f}s)")


if __name__ == "__main__":
    main()
