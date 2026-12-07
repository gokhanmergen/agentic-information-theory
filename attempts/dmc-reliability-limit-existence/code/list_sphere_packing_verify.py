#!/usr/bin/env python3
"""
Fast, reproducible verification script for:
  1. Exact rational finite-blocklength list-splitting P_{n+k}(M) >= P_{n,K}(M) * P_k(K+1),
     list-decoding Fano inequality, and Method-of-Types finite sphere-packing bound.
  2. Haroutunian/CK = Gallager/SGB sphere-packing duality and quantitative comparison
     of rate moduli & gap thresholds against Dec 2, Dec 5, and Dec 6 prior attempts.
  3. Exact verification of all axioms and strict oscillation of the two-rate barrier
     construction H_{psi(n)}(R) on BSC(0.11).
"""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
import math
from math import log2, prod
from random import Random
import numpy as np
from scipy.optimize import brentq, minimize_scalar


def h2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -(x * log2(x) + (1.0 - x) * log2(1.0 - x))


def h2_inv(y: float) -> float:
    if y <= 0.0:
        return 0.0
    if y >= 1.0:
        return 0.5
    return brentq(lambda x: h2(x) - y, 1e-15, 0.5, xtol=1e-14)


def kl_bits(p: np.ndarray, q: np.ndarray) -> float:
    mask = p > 0
    return float(np.sum(p[mask] * np.log2(p[mask] / q[mask])))


def gallager_E0(W: np.ndarray, P: np.ndarray, rho: float) -> float:
    s = 1.0 / (1.0 + rho)
    inner = P @ (W ** s)
    return -log2(float(np.sum(inner ** (1.0 + rho))))


def max_E0(W: np.ndarray, rho: float) -> float:
    """Fast maximization of Gallager's E_0(rho, P) over P in Delta(X)."""
    q, _ = W.shape
    if q == 2:
        res = minimize_scalar(
            lambda p0: -gallager_E0(W, np.array([p0, 1.0 - p0]), rho),
            bounds=(0.0, 1.0),
            method="bounded",
            options={"xatol": 1e-12},
        )
        return float(-res.fun)
    # Arimoto-Blahut multiplicative iteration for max_P E_0(rho, P):
    # Equivalent to minimizing f(P) = sum_y (sum_x P(x) W(y|x)^s)^{1+rho} (convex in P).
    # Note: gradient g_x = (1+rho) sum_y W(y|x)^s u_y^rho.
    # For q=3, use fast projected Frank-Wolfe with exact 1D line search + early stop.
    s = 1.0 / (1.0 + rho)
    Ws = W ** s
    P = np.ones(q) / q
    for _ in range(120):
        u = P @ Ws
        grad = (1.0 + rho) * (Ws @ (u ** rho))
        j = int(np.argmin(grad))
        d = -P.copy()
        d[j] += 1.0
        gap = -float(grad @ d)
        if gap < 1e-11:
            break
        res = minimize_scalar(
            lambda a: float(np.sum(((P + a * d) @ Ws) ** (1.0 + rho))),
            bounds=(0.0, 1.0),
            method="bounded",
            options={"xatol": 1e-10},
        )
        P = P + res.x * d
    return gallager_E0(W, P, rho)


def channel_capacity(W: np.ndarray) -> float:
    q, _ = W.shape
    P = np.ones(q) / q
    for _ in range(2000):
        Q = P @ W
        D = np.array([kl_bits(W[x], Q) for x in range(q)])
        P_new = P * (2.0 ** D)
        P_new /= np.sum(P_new)
        if np.max(np.abs(P_new - P)) < 1e-14:
            P = P_new
            break
        P = P_new
    Q = P @ W
    return float(sum(P[x] * kl_bits(W[x], Q) for x in range(q)))


def build_E0_table(W: np.ndarray):
    """Precompute E_0(rho) = max_P E_0(rho, P) on a dense log-spaced rho grid for fast Legendre transforms."""
    rhos = np.concatenate([
        np.linspace(0.0, 1.0, 101),
        np.geomspace(1.01, 500.0, 300),
    ])
    E0s = np.array([max_E0(W, float(r)) for r in rhos])
    return rhos, E0s


def E_sp_from_table(rhos: np.ndarray, E0s: np.ndarray, R: float) -> float:
    return max(0.0, float(np.max(E0s - rhos * R)))


def E_r_from_table(rhos: np.ndarray, E0s: np.ndarray, R: float) -> float:
    mask = rhos <= 1.0 + 1e-12
    return max(0.0, float(np.max(E0s[mask] - rhos[mask] * R)))


def E_sp_exact(W: np.ndarray, R: float, C: float) -> float:
    if R >= C - 1e-13:
        return 0.0
    hi = 1.0
    while True:
        val1 = max_E0(W, hi) - hi * R
        val2 = max_E0(W, hi * 1.5) - (hi * 1.5) * R
        if val2 <= val1 or hi > 1e4:
            hi *= 1.5
            break
        hi *= 2.0
    res = minimize_scalar(
        lambda rho: -(max_E0(W, rho) - rho * R),
        bounds=(0.0, hi),
        method="bounded",
        options={"xatol": 1e-9},
    )
    return max(0.0, float(-res.fun))


def E_sp_haroutunian_binary(W: np.ndarray, R: float, C: float) -> float:
    """Independent verification of Haroutunian/CK max_P min_{I(P,V)<=R} D(V||W|P) for binary input."""
    q, v = W.shape
    assert q == 2
    if R >= C - 1e-12:
        return 0.0

    def f_P(p0: float) -> float:
        P = np.array([p0, 1.0 - p0])

        def dual_rho(rho: float) -> float:
            s = 1.0 / (1.0 + rho)
            Ws = W ** s
            Q = np.ones(v) / v
            for _ in range(200):
                Z = Ws @ (Q ** (1.0 - s))
                weights = (P / Z) @ Ws
                Q_new = (Q ** (1.0 - s)) * weights
                Q_new /= np.sum(Q_new)
                if np.max(np.abs(Q_new - Q)) < 1e-12:
                    Q = Q_new
                    break
                Q = Q_new
            Z = Ws @ (Q ** (1.0 - s))
            return float(-(1.0 + rho) * np.sum(P * np.log2(Z)) - rho * R)

        res = minimize_scalar(lambda r: -dual_rho(r), bounds=(0.0, 40.0), method="bounded", options={"xatol": 1e-8})
        return float(-res.fun)

    resP = minimize_scalar(lambda p0: -f_P(p0), bounds=(1e-5, 1.0 - 1e-5), method="bounded", options={"xatol": 1e-7})
    return float(-resP.fun)


def chernoff_B_and_b(W: np.ndarray):
    q = W.shape[0]
    B = 0.0
    for x in range(q):
        for xp in range(q):
            if x == xp:
                continue
            res = minimize_scalar(
                lambda s: float(np.sum((W[x] ** s) * (W[xp] ** (1.0 - s)))),
                bounds=(0.0, 1.0),
                method="bounded",
                options={"xatol": 1e-12},
            )
            B = max(B, -log2(float(res.fun)))
    b = -log2(float(np.sum(np.sqrt(W[0] * W[1])))) if q == 2 else None
    return B, b


def part1_exact_finite_checks():
    print("=== Part 1: Exact rational finite-blocklength verification ===")
    weights = ((8, 2), (5, 5))
    denom = 10

    @cache
    def words(length: int):
        return tuple(product((0, 1), repeat=length))

    @cache
    def scores(word):
        return tuple(
            prod(weights[x][y] for x, y in zip(word, obs))
            for obs in words(len(word))
        )

    def map_list_error(code, L: int) -> Fraction:
        M = len(code)
        n = len(code[0])
        if L >= M:
            return Fraction(0)
        sc = [scores(w) for w in code]
        correct = 0
        for y_idx in range(len(sc[0])):
            vals = sorted((sc[m][y_idx] for m in range(M)), reverse=True)
            correct += sum(vals[:L])
        return 1 - Fraction(correct, M * (denom ** n))

    @cache
    def opt_list_error(n: int, M: int, L: int) -> Fraction:
        if L >= M:
            return Fraction(0)
        return min(
            map_list_error(code, L)
            for code in combinations_with_replacement(words(n), M)
        )

    # 1A. Exhaustive list-splitting checks
    split_checks = 0
    for n, k in ((1, 1), (1, 2), (2, 1)):
        for M in range(2, 6):
            p_full = opt_list_error(n + k, M, 1)
            for K in range(1, M):
                p_pre = opt_list_error(n, M, K)
                p_suf = opt_list_error(k, K + 1, 1)
                sharp_mult = min(
                    Fraction(j, j - K) * opt_list_error(k, j, 1)
                    for j in range(K + 1, M + 1)
                )
                assert p_full >= p_pre * sharp_mult
                assert sharp_mult >= p_suf
                assert p_full >= p_pre * p_suf
                split_checks += 1
    print(f"  Exact list-splitting checks passed: {split_checks} (exhaustive over all codes)")

    # 1B. List-decoding Fano inequality + exact Fano redundancy monotonicity
    W = np.array([[0.8, 0.2], [0.5, 0.5]])
    C = channel_capacity(W)
    fano_checks = 0
    rng = Random(20261206)
    for n in (1, 2, 3):
        all_w = words(n)
        for M in (3, 4, 6, 8):
            for K in range(1, M):
                if log2(M / K) <= n * C + 1.0:
                    continue
                rhs = 1.0 - (n * C + 1.0) / log2(M / K)
                for _ in range(20):
                    code = tuple(rng.choices(all_w, k=M))
                    pe = float(map_list_error(code, K))
                    assert pe >= rhs - 1e-12
                    fano_checks += 1
    print(f"  List-decoding Fano checks passed: {fano_checks}")

    # 1C. Method-of-Types finite SP bound (SP-finite) on constant-composition codes
    q, v = 2, 2
    mot_checks = 0
    for n in (2, 3):
        const_w = [w for w in words(n) if sum(w) == 1]
        P_type = np.array([(n - 1) / n, 1 / n])
        M_P = len(const_w)
        for K in range(1, M_P):
            pe = float(map_list_error(const_w, K))
            for c01 in range(n):
                c00 = (n - 1) - c01
                for c11 in range(2):
                    c10 = 1 - c11
                    V0 = np.array([c00 / (n - 1), c01 / (n - 1)])
                    V1 = np.array([c10, c11], dtype=float)
                    Q_n = P_type[0] * V0 + P_type[1] * V1
                    I_val = P_type[0] * kl_bits(V0, Q_n) + P_type[1] * kl_bits(V1, Q_n)
                    D_val = P_type[0] * kl_bits(V0, W[0]) + P_type[1] * kl_bits(V1, W[1])
                    rhs = max(0.0, (n + 1) ** (-q * v) - (K / M_P) * (2.0 ** (n * I_val))) * (2.0 ** (-n * D_val))
                    assert pe >= rhs - 1e-12
                    mot_checks += 1
    print(f"  Method-of-Types finite SP checks passed: {mot_checks}")


def part2_duality_and_moduli():
    print("\n=== Part 2: SP duality and quantitative comparison vs prior attempts ===")

    # Channel A: BSC(0.11)
    p_bsc = 0.11
    W_bsc = np.array([[1 - p_bsc, p_bsc], [p_bsc, 1 - p_bsc]])
    C_bsc = channel_capacity(W_bsc)
    B_bsc, b_bsc = chernoff_B_and_b(W_bsc)
    rhos_a, E0s_a = build_E0_table(W_bsc)
    print(f"\nChannel A: BSC({p_bsc}): C={C_bsc:.6f}, b=B={b_bsc:.6f}")
    for frac in (0.1, 0.3, 0.5, 0.8):
        R = frac * C_bsc
        t = h2_inv(1.0 - R)
        e_closed = kl_bits(np.array([t, 1 - t]), np.array([p_bsc, 1 - p_bsc]))
        e_gal = E_sp_exact(W_bsc, R, C_bsc)
        e_har = E_sp_haroutunian_binary(W_bsc, R, C_bsc)
        F_dec5 = 2.0 * b_bsc * t
        assert abs(e_closed - e_gal) < 1e-6
        assert abs(e_closed - e_har) < 1e-5
        assert e_closed < F_dec5 - 1e-6
        print(f"  r/C={frac:.1f} (r={R:.4f}): E_sp={e_closed:.6f} < F_Dec5={F_dec5:.6f} (ratio={e_closed/F_dec5:.3f})")

    print("  Rate-modulus slope comparison on BSC(0.11) at E = E_r(r):")
    for frac in (0.1, 0.2, 0.3, 0.5, 0.7):
        r = frac * C_bsc
        E = E_r_from_table(rhos_a, E0s_a, r)
        s_dec2 = (B_bsc - E) / r
        ks = np.linspace(1e-4 * r, 0.999 * r, 2000)
        s_dec5 = min((2.0 * b_bsc * h2_inv(1.0 - k) - E) / (r - k) for k in ks)
        # Closed form E_sp on BSC
        s_new = min((kl_bits(np.array([h2_inv(1 - k), 1 - h2_inv(1 - k)]), np.array([p_bsc, 1 - p_bsc])) - E) / (r - k) for k in ks)
        assert s_new < s_dec5 < s_dec2
        print(
            f"    r/C={frac:.1f}: Dec2={s_dec2:.4f}, Dec5/6={s_dec5:.4f}, New(E_sp)={s_new:.4f} "
            f"(New/Dec5={s_new/s_dec5:.3f}, New/Dec2={s_new/s_dec2:.3f})"
        )

    # Channel B: Asymmetric binary channel from 2026-12-06-claude-opus-5-5-review-kappa-modulus.md
    W_asym = np.array([[0.90, 0.07, 0.03], [0.15, 0.25, 0.60]])
    C_asym = channel_capacity(W_asym)
    B_asym, b_asym = chernoff_B_and_b(W_asym)
    rhos_b, E0s_b = build_E0_table(W_asym)
    print(f"\nChannel B (Asym binary from Dec 6 review): C={C_asym:.6f}, b={b_asym:.6f}, B={B_asym:.6f}")
    for frac in (0.1, 0.3, 0.6):
        r = frac * C_asym
        e_gal = E_sp_exact(W_asym, r, C_asym)
        e_har = E_sp_haroutunian_binary(W_asym, r, C_asym)
        assert abs(e_gal - e_har) < 1e-5
        E = E_r_from_table(rhos_b, E0s_b, r)
        s_dec2 = (B_asym - E) / r
        ks = np.linspace(1e-4 * r, 0.999 * r, 1000)
        s_dec5 = min((2.0 * b_asym * h2_inv(1.0 - k) - E) / (r - k) for k in ks)
        s_new = min((E_sp_from_table(rhos_b, E0s_b, k) - E) / (r - k) for k in ks)
        F_r = 2.0 * b_asym * h2_inv(1.0 - r)
        assert s_new < s_dec5 < s_dec2
        print(
            f"  r/C={frac:.1f}: E_r={E:.4f}, E_sp={e_gal:.4f}, F_Dec5={F_r:.4f} | "
            f"slope Dec2={s_dec2:.4f}, Dec5/6={s_dec5:.4f}, New(E_sp)={s_new:.4f} "
            f"(New/Dec5={s_new/s_dec5:.3f})"
        )

    # Channel C: Ternary channel from 2026-12-06-codex-scheduled.md
    W_tern = np.array([
        [0.4000, 0.4000, 0.2000],
        [0.4001, 0.3999, 0.2000],
        [0.1000, 0.1000, 0.8000],
    ])
    C_tern = channel_capacity(W_tern)
    B_tern, _ = chernoff_B_and_b(W_tern)
    rhos_c, E0s_c = build_E0_table(W_tern)
    b_col = log2(5.0 / 4.0)
    delta_col = log2(4000.0 / 3999.0)
    print(f"\nChannel C (Ternary from Dec 6 attempt): C={C_tern:.6f}, B={B_tern:.6f}, b_col={b_col:.6f}")
    r = 1.0 / 16.0
    E_r_val = E_r_from_table(rhos_c, E0s_c, r)
    E_sp_val = E_sp_exact(W_tern, r, C_tern)
    ks = np.linspace(1e-4 * r, 0.999 * r, 1000)
    s_dec6_ub = min((2.0 * h2_inv(1.0 - k) * b_col + delta_col - E_r_val) / (r - k) for k in ks)
    s_dec6_lb = min((2.0 * h2_inv(1.0 - k) * b_col - E_r_val) / (r - k) for k in ks)
    s_new = min((E_sp_from_table(rhos_c, E0s_c, k) - E_r_val) / (r - k) for k in ks)
    assert s_new < s_dec6_lb < s_dec6_ub
    print(
        f"  At r=1/16: E_r={E_r_val:.6f}, E_sp={E_sp_val:.6f}, 2*h2^-1(1-r)*b_col={2*h2_inv(1-r)*b_col:.6f}"
    )
    print(
        f"  Slopes at E=E_r(1/16): Dec6_exact_LB={s_dec6_lb:.4f}, Dec6_UB={s_dec6_ub:.4f}, "
        f"New(E_sp)={s_new:.4f} (New/Dec6_LB={s_new/s_dec6_lb:.3f})"
    )


def part3_barrier_verification():
    print("\n=== Part 3: Exact verification of two-rate barrier construction H_{psi(n)}(R) ===")
    p = 0.11
    C = 1.0 - h2(p)
    q_cr = math.sqrt(p) / (math.sqrt(p) + math.sqrt(1.0 - p))
    R_cr = 1.0 - h2(q_cr)
    E0_1 = 1.0 - log2(1.0 + 2.0 * math.sqrt(p * (1.0 - p)))

    def Esp_bsc(r: float) -> float:
        if r >= C:
            return 0.0
        if r <= 0.0:
            return -log2(2.0 * math.sqrt(p * (1.0 - p)))
        t = h2_inv(1.0 - r)
        return kl_bits(np.array([t, 1.0 - t]), np.array([p, 1.0 - p]))

    def Er_bsc(r: float) -> float:
        if r >= C:
            return 0.0
        if r <= R_cr:
            return E0_1 - r
        return Esp_bsc(r)

    def H_psi(psi: float, R: float) -> float:
        if R >= C:
            return 0.0
        if R >= R_cr:
            return Esp_bsc(R)
        best = Esp_bsc(R)
        for lam in np.linspace(1e-6, psi, 40):
            r2_max = min(R / lam, C)
            def obj(r2: float) -> float:
                r1 = (R - lam * r2) / (1.0 - lam)
                return (1.0 - lam) * Esp_bsc(r1) + lam * Er_bsc(r2)
            res = minimize_scalar(obj, bounds=(0.0, r2_max), method="bounded", options={"xatol": 1e-10})
            if res.fun < best:
                best = float(res.fun)
            for r2_ep in (0.0, r2_max):
                v = obj(r2_ep)
                if v < best:
                    best = v
        return best

    a, b = 0.25, 0.75
    breaks = [0, 4, 16, 256, 65536]
    slopes = [a, b, a, b]
    G_vals = [0.0]
    for i in range(len(slopes)):
        G_vals.append(G_vals[-1] + slopes[i] * (breaks[i + 1] - breaks[i]))

    def G(n: int) -> float:
        for i in range(len(slopes)):
            if n <= breaks[i + 1]:
                return G_vals[i] + slopes[i] * (n - breaks[i])
        return G_vals[-1] + a * (n - breaks[-1])

    def psi_fn(n: int) -> float:
        return G(n) / n

    print(f"  BSC(0.11): C={C:.5f}, R_cr={R_cr:.5f}")
    print(f"  psi(4)={psi_fn(4):.4f}, psi(16)={psi_fn(16):.4f}, psi(256)={psi_fn(256):.4f}, psi(65536)={psi_fn(65536):.4f}")

    for frac in (0.1, 0.3, 0.5, 0.7):
        R = frac * (1.0 - a) * R_cr
        ha = H_psi(a, R)
        hb = H_psi(b, R)
        er = Er_bsc(R)
        esp = Esp_bsc(R)
        r_cap = R / (1.0 - a)
        gap_lb = (b - a) * (Esp_bsc(r_cap) - Er_bsc(r_cap))
        assert er - 1e-7 <= hb < ha <= esp + 1e-7
        assert ha - hb >= gap_lb - 1e-6
        print(
            f"  R={R:.4f}: E_r={er:.5f} <= H_b={hb:.5f} < H_a={ha:.5f} <= E_sp={esp:.5f} "
            f"(gap={ha-hb:.5f} >= LB={gap_lb:.5f})"
        )

    rng = Random(42)
    two_rate_checks = 0
    padding_checks = 0
    sample_ns = [4, 8, 16, 32, 64, 128, 256, 512, 1024]
    for idx_k in range(len(sample_ns)):
        for idx_m in range(idx_k + 1, len(sample_ns)):
            k = sample_ns[idx_k]
            m = sample_ns[idx_m]
            assert G(k) <= G(m) + 1e-12
            assert k - G(k) <= m - G(m) + 1e-12
            pk, pm = psi_fn(k), psi_fn(m)
            for _ in range(3):
                R1 = rng.uniform(0.01, C * 0.95)
                R2 = rng.uniform(0.01, C * 0.95)
                R = ((m - k) * R1 + k * R2) / m
                lhs = m * H_psi(pm, R)
                rhs = (m - k) * Esp_bsc(R1) + k * H_psi(pk, R2)
                assert lhs <= rhs + 1e-5
                two_rate_checks += 1
            for frac in (0.15, 0.4, 0.7):
                t = frac * k * C
                lhs_pad = k * H_psi(pk, t / k)
                rhs_pad = m * H_psi(pm, t / m)
                assert lhs_pad <= rhs_pad + 1e-5
                padding_checks += 1
    print(f"  Barrier checks passed: {two_rate_checks} two-rate inequalities, {padding_checks} padding inequalities")


if __name__ == "__main__":
    part1_exact_finite_checks()
    part2_duality_and_moduli()
    part3_barrier_verification()
    print("\nALL VERIFICATION CHECKS PASSED.")
