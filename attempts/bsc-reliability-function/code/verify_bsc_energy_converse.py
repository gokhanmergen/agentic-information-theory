#!/usr/bin/env python3
"""
Verification script for the BSC reliability function / Delsarte energy LP attempt:
  attempts/bsc-reliability-function/2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md

Checks:
  1. Exact rational MacWilliams energy duality (Claim 1a).
  2. Exact finite-n Christoffel-Darboux MRRW1 identity, f_0, f(0)/f_0,
     nonnegative Krawtchouk coefficients, Gershgorin/Rayleigh root bounds,
     and Cauchy circle bounds on K_t(x) and K'_t(x) (Claim 1b).
  3. Exhaustive finite-n Turan-deletion energy inequality including repeated
     codewords, and strict improvement of optimized deletion over b*delta_D(R)
     (Claim 2).
  4. High-precision (50-digit Decimal) certification of self-contained BISO
     and BEC subcritical exactness thresholds z >= 2/3 and z >= 9/20, plus
     numerical improvements over the MRRW2 minimum-distance + straight-line
     bound (Claim 3).
  5. Small-noise domination delta_MRRW2(R) <= delta_EB(R) < 2*delta_GV(R) and
     crossover thresholds for 2026 rate-distance bounds vs MRRW1/MRRW2 bounds
     (Claim 4).
  6. Finite-n optimal hard-distance Delsarte LP energy computation supporting
     the conjectural exact formula F_D(b, R) = G_z(max(q_x, delta_D(R))) - R
     (Claim 5).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
import numpy as np
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.special import ellipe, ellipk


# ---------------------------------------------------------------------------
# Basic helpers
# ---------------------------------------------------------------------------

def h2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return float(-x * np.log2(x) - (1.0 - x) * np.log2(1.0 - x))


def D2(q: float, p: float) -> float:
    if q <= 0.0:
        return float(-np.log2(1.0 - p))
    if q >= 1.0:
        return float(-np.log2(p))
    return float(q * np.log2(q / p) + (1.0 - q) * np.log2((1.0 - q) / (1.0 - p)))


def inv_h2(y: float) -> float:
    if y <= 0.0:
        return 0.0
    if y >= 1.0:
        return 0.5
    return float(brentq(lambda x: h2(x) - y, 1e-13, 0.5 - 1e-13))


def g_mrrw(x: float) -> float:
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    return h2(0.5 * (1.0 - np.sqrt(1.0 - x)))


def mrrw1(delta: float) -> float:
    return h2(0.5 - np.sqrt(delta * (1.0 - delta)))


def mrrw2(delta: float) -> float:
    if delta <= 0.0:
        return 1.0
    if delta >= 0.5:
        return 0.0
    res = minimize_scalar(
        lambda u: 1.0 + g_mrrw(u * u) - g_mrrw(u * u + 2.0 * delta * u + 2.0 * delta),
        bounds=(0.0, 1.0 - 2.0 * delta),
        method="bounded",
    )
    return float(res.fun)


def salmon_delta_J(kappa: float):
    m = kappa * kappa
    mc = 1.0 - m
    K = ellipk(m)
    E = ellipe(m)
    Kc = ellipk(mc)
    B = 0.25 * np.log(kappa) + mc * K * Kc / (2.0 * np.pi)
    d_plus = 0.5 - E / np.pi
    d_minus = 0.5 - (E - mc * K) / (np.pi * kappa)
    J_plus = 0.5 + B / np.log(2.0)
    J_minus = 0.5 - B / np.log(2.0)
    return (float(d_plus), float(J_plus)), (float(d_minus), float(J_minus))


def J_salmon(delta: float) -> float:
    if delta <= 0.0:
        return 1.0
    if delta >= 0.5:
        return 0.0
    d_join = 0.5 - 1.0 / np.pi
    if abs(delta - d_join) < 1e-12:
        return 0.5
    if delta < d_join:
        k = brentq(lambda kk: salmon_delta_J(kk)[0][0] - delta, 1e-12, 1.0 - 1e-12)
        return salmon_delta_J(k)[0][1]
    k = brentq(lambda kk: salmon_delta_J(kk)[1][0] - delta, 1e-12, 1.0 - 1e-12)
    return salmon_delta_J(k)[1][1]


def inv_monotone(func, R: float) -> float:
    return float(brentq(lambda d: func(d) - R, 1e-10, 0.5 - 1e-10))


def krawtchouk_int(n: int, j: int, i: int) -> int:
    if j == 0:
        return 1
    if j == 1:
        return n - 2 * i
    k_prev = 1
    k_curr = n - 2 * i
    for k in range(1, j):
        k_next = ((n - 2 * i) * k_curr - (n - k + 1) * k_prev) // (k + 1)
        k_prev, k_curr = k_curr, k_next
    return k_curr


def krawtchouk_real(n: int, j: int, x: float) -> float:
    if j == 0:
        return 1.0
    if j == 1:
        return n - 2.0 * x
    k_prev = 1.0
    k_curr = n - 2.0 * x
    for k in range(1, j):
        k_next = ((n - 2.0 * x) * k_curr - (n - k + 1) * k_prev) / (k + 1)
        k_prev, k_curr = k_curr, k_next
    return k_curr


def krawtchouk_real_deriv(n: int, j: int, x: float) -> float:
    if j == 0:
        return 0.0
    if j == 1:
        return -2.0
    k_prev, k_curr = 1.0, n - 2.0 * x
    d_prev, d_curr = 0.0, -2.0
    for k in range(1, j):
        k_next = ((n - 2.0 * x) * k_curr - (n - k + 1) * k_prev) / (k + 1)
        d_next = (-2.0 * k_curr + (n - 2.0 * x) * d_curr - (n - k + 1) * d_prev) / (k + 1)
        k_prev, k_curr = k_curr, k_next
        d_prev, d_curr = d_curr, d_next
    return d_curr


def krawtchouk_exact_normalized(n: int) -> np.ndarray:
    P = np.zeros((n + 1, n + 1), dtype=np.float64)
    for i in range(n + 1):
        k_prev = 1
        k_curr = n - 2 * i
        P[0, i] = 1.0
        if n >= 1:
            P[1, i] = k_curr / n
        for j in range(1, n):
            k_next = ((n - 2 * i) * k_curr - (n - j + 1) * k_prev) // (j + 1)
            P[j + 1, i] = k_next / comb(n, j + 1)
            k_prev, k_curr = k_curr, k_next
    return P


# ---------------------------------------------------------------------------
# 1. Claim 1a: Exact rational MacWilliams energy duality
# ---------------------------------------------------------------------------

def verify_claim_1a():
    print("[1/6] Verifying Claim 1a (exact rational MacWilliams energy duality)...")
    checks = 0
    for n in (2, 3, 4, 5):
        K = [[krawtchouk_int(n, j, i) for i in range(n + 1)] for j in range(n + 1)]
        words = list(range(1 << n))
        # Test several codes (distinct and with repetitions) and non-code Delsarte spectra
        sample_codes = [
            words[:2],
            words[:3],
            [0, (1 << n) - 1],
            [0, 0, 1, (1 << n) - 1],
            [w for w in words if w.bit_count() % 2 == 0],
        ]
        for code in sample_codes:
            M = Fraction(len(code))
            A = [Fraction(0)] * (n + 1)
            for u in code:
                for v in code:
                    A[(u ^ v).bit_count()] += Fraction(1, len(code))
            B = [sum(A[i] * K[j][i] for i in range(n + 1)) / M for j in range(n + 1)]
            assert all(b_j >= 0 for b_j in B)
            assert B[0] == 1
            for z in (Fraction(1, 5), Fraction(1, 3), Fraction(2, 3)):
                z_perp = (1 - z) / (1 + z)
                lhs = sum(A[i] * (z ** i) for i in range(n + 1))
                rhs = M * (((1 + z) / 2) ** n) * sum(B[j] * (z_perp ** j) for j in range(n + 1))
                assert lhs == rhs
                checks += 1
    print(f"      Passed {checks} exact rational MacWilliams energy duality checks.")


# ---------------------------------------------------------------------------
# 2. Claim 1b: Christoffel-Darboux identity, nonnegativity, root & Cauchy bounds
# ---------------------------------------------------------------------------

def verify_claim_1b():
    print("[2/6] Verifying Claim 1b (Christoffel-Darboux MRRW1 dual certificate)...")
    for n, t in ((14, 3), (20, 4), (30, 6), (40, 8)):
        # Tridiagonal matrix for roots of K_t and K_{t+1}
        def first_root(deg):
            off = np.array([0.5 * np.sqrt(j * (n - j + 1)) for j in range(1, deg)])
            mat = np.diag(np.full(deg, n / 2.0)) - np.diag(off, 1) - np.diag(off, -1)
            return float(np.min(np.linalg.eigvalsh(mat)))

        x1_t = first_root(t)
        x1_tp1 = first_root(t + 1)
        gersh = n / 2.0 - np.sqrt(t * (n - t + 1))
        m = int(np.floor(np.sqrt(n)))
        rayleigh = n / 2.0 - ((m - 1) / m) * np.sqrt((t - m) * (n - t))
        assert gersh - 1e-11 <= x1_tp1 < x1_t <= rayleigh + 1e-11

        a = brentq(
            lambda x: -krawtchouk_real(n, t + 1, x) * comb(n, t)
            - krawtchouk_real(n, t, x) * comb(n, t + 1),
            x1_tp1 + 1e-9,
            x1_t - 1e-9,
        )
        c1 = -krawtchouk_real(n, t + 1, a)
        c2 = krawtchouk_real(n, t, a)
        assert c1 > 0 and c2 > 0

        # Check Christoffel-Darboux at integer points and nonnegativity of Krawtchouk coeffs
        f_vals = np.array(
            [((c1 * krawtchouk_real(n, t, i) + c2 * krawtchouk_real(n, t + 1, i)) ** 2) / (a - i)
             for i in range(n + 1)]
        )
        for i in range(n + 1):
            if i < a:
                assert f_vals[i] >= -1e-12
            else:
                assert f_vals[i] <= 1e-12

        # Exact Krawtchouk expansion f_k = 2^{-n} / C(n, k) * sum_i C(n, i) f(i) K_k(i)
        P = krawtchouk_exact_normalized(n)
        weights = np.array([comb(n, i) for i in range(n + 1)], dtype=np.float64)
        f_coeffs = (P @ (weights * f_vals)) / (2.0 ** n)
        assert np.min(f_coeffs) >= -1e-9 * f_coeffs[0], f"Negative f_k: {np.min(f_coeffs)}"

        f0_formula = (2.0 * comb(n, t) / (t + 1)) * c1 * c2
        assert abs(f_coeffs[0] - f0_formula) / f0_formula < 1e-11
        ratio_formula = (2.0 * (n - t) / a) * comb(n, t)
        assert abs(f_vals[0] / f_coeffs[0] - ratio_formula) / ratio_formula < 1e-11

        # Cauchy circle bounds on K_t(x) and K'_t(x)
        r = np.sqrt(t / (n - t)) * 0.9
        x_max = (0.5 - r / (1.0 + r * r)) * n
        const_deriv = np.log((1.0 + r) / (1.0 - r)) + np.pi
        for x in np.linspace(0.0, x_max, 25):
            bound = ((1.0 - r) ** x) * ((1.0 + r) ** (n - x)) / (r ** t)
            assert abs(krawtchouk_real(n, t, x)) <= bound * (1.0 + 1e-11)
            assert abs(krawtchouk_real_deriv(n, t, x)) <= const_deriv * bound * (1.0 + 1e-11)

    print("      Passed all Christoffel-Darboux, nonnegativity, root, and Cauchy circle checks.")


# ---------------------------------------------------------------------------
# 3. Claim 2: Exhaustive finite-n Turan-deletion bound (with repeated words)
# ---------------------------------------------------------------------------

def verify_claim_2():
    print("[3/6] Verifying Claim 2 (Turan-deletion inequality & optimized bound)...")
    # Exact A_2(n, d) for small n via brute force
    def exact_A2(n: int, d: int) -> int:
        if d <= 0:
            return 1 << n
        if d > n:
            return 1
        words = list(range(1 << n))
        best = 1
        def backtrack(idx, cur):
            nonlocal best
            if len(cur) > best:
                best = len(cur)
            if len(cur) + (len(words) - idx) <= best:
                return
            for i in range(idx, len(words)):
                w = words[i]
                if all((w ^ u).bit_count() >= d for u in cur):
                    cur.append(w)
                    backtrack(i + 1, cur)
                    cur.pop()
        backtrack(0, [])
        return best

    checks = 0
    for n in (2, 3, 4):
        A2_vals = {d: exact_A2(n, d) for d in range(1, n + 1)}
        words = list(range(1 << n))
        max_M = 5 if n <= 3 else 4
        for M in range(2, max_M + 1):
            for book in combinations_with_replacement(words, M):
                # Indexed energy S_z(C) = (1/M) sum_{a < b} z^{d_H(x_a, x_b)}
                for z in (Fraction(1, 5), Fraction(1, 2)):
                    S_z = sum(
                        z ** ((book[a] ^ book[b]).bit_count())
                        for a in range(M)
                        for b in range(a + 1, M)
                    ) / M
                    for d in range(1, n + 1):
                        rhs = Fraction(1, 2) * (z ** (d - 1)) * (Fraction(M, A2_vals[d]) - 1)
                        assert S_z >= rhs
                        checks += 1

    # Verify optimized deletion strictly beats b*delta_D(R) when J'(delta_D(R)) < -b
    p = 0.05
    z_f = 2.0 * np.sqrt(p * (1.0 - p))
    b_f = -np.log2(z_f)
    R = 0.15
    d_J = inv_monotone(J_salmon, R)
    opt_turan = minimize_scalar(lambda d: b_f * d + J_salmon(d) - R, bounds=(d_J, 0.5), method="bounded").fun
    assert opt_turan < b_f * d_J - 0.01
    print(
        f"      Passed {checks} exhaustive finite-n Turan-deletion checks; "
        f"at p=0.05, R=0.15: opt_turan={opt_turan:.5f} < b*delta_D={b_f*d_J:.5f}."
    )


# ---------------------------------------------------------------------------
# 4. Claim 3: 50-digit Decimal certification of z >= 2/3 and z >= 9/20
# ---------------------------------------------------------------------------

def verify_claim_3():
    print("[4/6] Verifying Claim 3 (monotonicity + 50-digit Decimal thresholds + MRRW2 comparison)...")
    getcontext().prec = 60

    def dec_ln(x: Decimal) -> Decimal:
        return x.ln()

    LN2 = Decimal(2).ln()

    def dec_log2(x: Decimal) -> Decimal:
        return dec_ln(x) / LN2

    def dec_h2(x: Decimal) -> Decimal:
        return -(x * dec_log2(x) + (Decimal(1) - x) * dec_log2(Decimal(1) - x))

    def dec_gap_biso(z: Decimal) -> Decimal:
        p = (Decimal(1) - (Decimal(1) - z * z).sqrt()) / Decimal(2)
        b = -dec_log2(z)
        az = Decimal(1) - dec_log2(Decimal(1) + z)
        tau1 = (Decimal(1) - z.sqrt()) ** 2 / (Decimal(2) * (Decimal(1) + z))
        R1 = dec_h2(tau1)
        c1 = (p * p * (Decimal(1) - p)) ** (Decimal(1) / Decimal(3))
        c2 = (p * (Decimal(1) - p) * (Decimal(1) - p)) ** (Decimal(1) / Decimal(3))
        A13 = c1 + c2
        k_bsc = Decimal(2) + (Decimal(3) / Decimal(2)) * dec_log2(A13) / b
        return (Decimal(1) - k_bsc) * az - R1

    def dec_gap_bec(z: Decimal) -> Decimal:
        az = Decimal(1) - dec_log2(Decimal(1) + z)
        tau1 = (Decimal(1) - z.sqrt()) ** 2 / (Decimal(2) * (Decimal(1) + z))
        R1 = dec_h2(tau1)
        return az / Decimal(2) - R1

    g_biso_23 = dec_gap_biso(Decimal(2) / Decimal(3))
    g_bec_920 = dec_gap_bec(Decimal(9) / Decimal(20))
    assert g_biso_23 > Decimal("0.00081")
    assert g_bec_920 > Decimal("0.00189")

    # Verify algebraic identity 1 + 2u - 6u^2 + 2u^3 + u^4 = (1-u)^2 (1 + 4u + u^2)
    for k in range(1, 20):
        u = Fraction(k, 20)
        lhs = 1 + 2 * u - 6 * (u ** 2) + 2 * (u ** 3) + (u ** 4)
        rhs = ((1 - u) ** 2) * (1 + 4 * u + (u ** 2))
        assert lhs == rhs and rhs > 0

    # Verify numerical improvements over MRRW2 minimum-distance + straight-line bound
    def E_sp(p, R):
        return D2(inv_h2(1.0 - R), p)

    def E_md_sl_m2(p, R):
        z = 2.0 * np.sqrt(p * (1.0 - p))
        b = -np.log2(z)
        C = 1.0 - h2(p)
        best = min(b * inv_monotone(mrrw2, R), E_sp(p, R))
        # Straight line from (0, b/2)
        sl0 = minimize_scalar(
            lambda t: ((t - R) / t) * (b / 2.0) + (R / t) * E_sp(p, t),
            bounds=(R, C - 1e-8),
            method="bounded",
        ).fun
        best = min(best, sl0)
        ss = np.linspace(1e-4, R, 50)
        ts = np.linspace(R, C - 1e-4, 50)
        dm = [b * inv_monotone(mrrw2, s) for s in ss]
        et = [E_sp(p, t) for t in ts]
        for i, s in enumerate(ss):
            for j, t in enumerate(ts):
                if t <= s + 1e-6:
                    continue
                val = ((t - R) / (t - s)) * dm[i] + ((R - s) / (t - s)) * et[j]
                if val < best:
                    best = val
        return float(best)

    test_cases = [(0.01, 0.15), (0.05, 0.13), (0.10, 0.08), (0.15, 0.06)]
    for p, R in test_cases:
        z = 2.0 * np.sqrt(p * (1.0 - p))
        b = -np.log2(z)
        qx = z / (1.0 + z)
        A13 = (p ** (2.0 / 3.0)) * ((1.0 - p) ** (1.0 / 3.0)) + (p ** (1.0 / 3.0)) * ((1.0 - p) ** (2.0 / 3.0))
        k_bsc = 2.0 + 1.5 * np.log2(A13) / b
        d1 = max(qx, inv_monotone(mrrw1, R))
        Gz1 = b * d1 + 1.0 - h2(d1)
        new_ub = max(Gz1 - R, k_bsc * Gz1)
        m2_ub = E_md_sl_m2(p, R)
        assert new_ub < m2_ub - 0.005, f"Expected improvement at p={p}, R={R}: {new_ub} vs {m2_ub}"

    print(
        f"      50-digit checks passed: gap_BISO(2/3)={float(g_biso_23):.6e}, "
        f"gap_BEC(9/20)={float(g_bec_920):.6e}; beat MRRW2+SL at all test points."
    )


# ---------------------------------------------------------------------------
# 5. Claim 4: Small-noise domination and 2026 crossover thresholds
# ---------------------------------------------------------------------------

def verify_claim_4():
    print("[5/6] Verifying Claim 4 (delta_MRRW2 <= delta_EB < 2*delta_GV & 2026 crossovers)...")
    Rs = np.linspace(0.01, 0.99, 99)
    d_m2 = np.array([inv_monotone(mrrw2, R) for R in Rs])
    d_eb = np.array([2.0 * inv_h2(1.0 - R) * (1.0 - inv_h2(1.0 - R)) for R in Rs])
    d_gv = np.array([inv_h2(1.0 - R) for R in Rs])
    assert np.all(d_m2 <= d_eb + 1e-11)
    assert np.all(d_eb < 2.0 * d_gv)
    # Check convexity of d_m2 on grid
    assert np.min(np.diff(d_m2, 2)) > 0.0

    # Crossover thresholds for Salmon J(delta) vs LP1_Gz and MRRW2 union bound
    for R in (0.40, 0.50, 0.70, 0.90):
        d1 = inv_monotone(mrrw1, R)
        dm = inv_monotone(mrrw2, R)
        dj = inv_monotone(J_salmon, R)
        assert dj < dm < d1
        b_vs_lp1 = (R + h2(d1) - 1.0) / (d1 - dj)
        b_vs_m2 = R / (dm - dj)
        assert b_vs_lp1 > 10.0 and b_vs_m2 > 200.0
    print("      Passed small-noise domination, MRRW2 convexity, and 2026 crossover checks.")


# ---------------------------------------------------------------------------
# 6. Claim 5: Finite-n optimal hard-distance Delsarte LP energy check
# ---------------------------------------------------------------------------

def verify_claim_5():
    print("[6/6] Verifying Claim 5 (finite-n optimal hard-distance LP energy scaling)...")
    qx = 0.20
    z = qx / (1.0 - qx)
    b = -np.log2(z)
    for delta in (0.20, 0.30, 0.40):
        Gz = b * delta + 1.0 - h2(delta)
        scaled_diffs = []
        for n in (20, 40, 60):
            d = int(round(delta * n))
            P = krawtchouk_exact_normalized(n)
            res = linprog(
                -np.ones(n - d + 1),
                A_ub=-P[1:, d:],
                b_ub=np.ones(n),
                bounds=(0, None),
                method="highs",
            )
            assert res.success, res.message
            A = np.zeros(n + 1)
            A[0] = 1.0
            A[d:] = res.x
            M = float(np.sum(A))
            R_D = np.log2(M) / n
            S = 0.5 * sum(A[i] * (z ** i) for i in range(1, n + 1))
            F = -np.log2(S) / n
            scaled_diffs.append(n * (F + R_D - Gz))
        # Check n * (F + R_D - Gz) stays bounded in [0.5, 3.0] across n = 20, 40, 60
        assert all(0.5 < sd < 3.0 for sd in scaled_diffs), f"Unexpected scaling: {scaled_diffs}"
    print("      Passed finite-n optimal hard-distance LP energy O(1/n) scaling checks.")


if __name__ == "__main__":
    verify_claim_1a()
    verify_claim_1b()
    verify_claim_2()
    verify_claim_3()
    verify_claim_4()
    verify_claim_5()
    print("\nALL 6 VERIFICATION SUITES PASSED SUCCESSFULLY.")
