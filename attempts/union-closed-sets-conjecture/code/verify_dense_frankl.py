#!/usr/bin/env python3
"""
Rigorous verification and outward-rounded 40-digit Decimal certification for:
  attempts/union-closed-sets-conjecture/2026-12-05-gemini-4-neon-explicit-dense-frankl.md

Checks:
  1. Exhaustive exact-Fraction check of the Exact Fourier-Boundary Identity,
     Karpas cover-set bound |C(F)| <= 2^{n-1}, and Slice Stability Lemma on all
     union-closed families for n = 2, 3, 4.
  2. Exact-Fraction check of the matrix identity
       3 sum d_i^2 - 4 sum c_e^4 = 2 s^2 + W_2/2 - W_4
     on 50 random rational symmetric zero-diagonal matrices.
  3. Exhaustive check of ALL even Boolean functions on K = 2, 3, 4, 5 variables:
     verifies exact classification of purely degree-2 Boolean functions and
     exact minimum nonzero ||B - B_2||_2^2.
  4. Exhaustive check of all 8 sign patterns of 4-variable bent quadratics
     (verifying non-union-closure witnesses).
  5. Outward-rounded 40-digit Decimal certification of:
     - Claim 3 (Purely Degree-2 Boolean Stability): eta_0 = 3.0e-10 => eta_tot < 1/64
     - Claim 4a (Explicit Dense Frankl via Karpas Thm 1.3): c_0 = 4.9e-6
     - Claim 4b (100% self-contained Explicit Dense Frankl): c_0^elem = 7.4e-11
"""

from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import itertools
import random

# ============================================================================
# Helper: outward-rounded 40-digit Decimal arithmetic
# ============================================================================
getcontext().prec = 50
GUARD = Decimal("1e-35")  # conservative guard for transcendental ops (exp, sqrt)


def d_add_up(a, b):
    getcontext().rounding = ROUND_CEILING
    return a + b


def d_add_dn(a, b):
    getcontext().rounding = ROUND_FLOOR
    return a + b


def d_sub_up(a, b):
    getcontext().rounding = ROUND_CEILING
    return a - b


def d_sub_dn(a, b):
    getcontext().rounding = ROUND_FLOOR
    return a - b


def d_mul_up(a, b):
    assert a >= 0 and b >= 0
    getcontext().rounding = ROUND_CEILING
    return a * b


def d_mul_dn(a, b):
    assert a >= 0 and b >= 0
    getcontext().rounding = ROUND_FLOOR
    return a * b


def d_div_up(a, b):
    assert a >= 0 and b > 0
    getcontext().rounding = ROUND_CEILING
    return a / b


def d_div_dn(a, b):
    assert a >= 0 and b > 0
    getcontext().rounding = ROUND_FLOOR
    return a / b


def d_sqrt_up(a):
    assert a >= 0
    getcontext().rounding = ROUND_CEILING
    r = a.sqrt() + GUARD
    assert r * r >= a
    return r


def d_sqrt_dn(a):
    assert a >= 0
    getcontext().rounding = ROUND_FLOOR
    r = max(Decimal(0), a.sqrt() - GUARD)
    assert r * r <= a
    return r


def d_exp_up(x):
    # Safe upper bound on exp(x) for real x using Decimal.exp() + GUARD (or relative guard)
    getcontext().rounding = ROUND_CEILING
    val = x.exp()
    return val * (Decimal(1) + GUARD) + GUARD


def d_exp_dn(x):
    getcontext().rounding = ROUND_FLOOR
    val = x.exp()
    return max(Decimal(0), val * (Decimal(1) - GUARD) - GUARD)


def certify_stability_eta0(eta0_str, M_str):
    """
    Certify rigorously via outward-rounded Decimal arithmetic that for EVERY
    Boolean function h: {-1,1}^n -> {-1,1} with eta = ||h - h_2||_2^2 <= eta0:
        eta_tot = eta + C_cut + S_{H^c} < 1/64,
    using ONLY pure analytic inequalities (no grid scan over W2/W4):
      - W2 <= Delta, W4 <= Delta, (s - 1)^2 = eta^2, so W2 + W4 <= Delta
      - d_1 >= d1_min = s/3 - Delta/(6s) > 2s/7
      - g >= (d1_min - 2s/7) / 6
      - C_cut <= (d1_min + sqrt(Delta/2)) * Delta / g^2
      - S_{H^c} <= (sqrt(Delta)/2 + C_cut)^2 / (d1_min - C_cut)
    """
    eta0 = Decimal(eta0_str)
    M = Decimal(M_str)
    # Lower bound on s = 1 - eta >= 1 - eta0; upper bound s <= 1
    s_dn = d_sub_dn(Decimal(1), eta0)
    s_up = Decimal(1)

    # e in [e_dn, e_up]
    e_up = d_exp_up(Decimal(1))
    e_dn = d_exp_dn(Decimal(1))

    # a = e * sqrt(s) in [a_dn, a_up]
    a_up = d_mul_up(e_up, d_sqrt_up(s_up))
    a_dn = d_mul_dn(e_dn, d_sqrt_dn(s_dn))

    # Check M >= a_up (so M >= e * sqrt(s) holds for all s in [s_dn, 1])
    assert M >= a_up, f"Need M >= a_up: {M} < {a_up}"

    # Upper bound on exp(-1 - M/a): since a <= a_up, -M/a <= -M/a_up, so
    # exp(-1 - M/a) <= exp(-1 - M/a_up)
    neg_arg_up = d_sub_up(Decimal(-1), d_div_dn(M, a_up))
    em_up = d_exp_up(neg_arg_up)

    # Upper bound on bracket:
    # (M^2 - 1)^2 + 4*a*(M^3 + 3*a*M^2 + 6*a^2*M + 6*a^3) - 4*a*(M + a)
    # Note the subtracted term 4*a*(M+a) is bounded below using a_dn; positive terms use a_up
    M2 = d_mul_up(M, M)
    M3 = d_mul_up(M2, M)
    a2_up = d_mul_up(a_up, a_up)
    a3_up = d_mul_up(a2_up, a_up)

    term1 = d_mul_up(d_sub_up(M2, Decimal(1)), d_sub_up(M2, Decimal(1)))
    poly_in = d_add_up(
        M3,
        d_add_up(
            d_mul_up(Decimal(3), d_mul_up(a_up, M2)),
            d_add_up(
                d_mul_up(Decimal(6), d_mul_up(a2_up, M)),
                d_mul_up(Decimal(6), a3_up),
            ),
        ),
    )
    term2 = d_mul_up(Decimal(4), d_mul_up(a_up, poly_in))
    # Conservatively drop -4*a*(M+a) (or subtract lower bound 4*a_dn*(M+a_dn))
    sub_dn = d_mul_dn(Decimal(4), d_mul_dn(a_dn, d_add_dn(M, a_dn)))
    bracket_up = d_sub_up(d_add_up(term1, term2), sub_dn)
    tail_up = d_mul_up(em_up, bracket_up)

    # First term: (M + 1)^2 * eta0
    Mp1 = d_add_up(M, Decimal(1))
    main_up = d_mul_up(d_mul_up(Mp1, Mp1), eta0)
    Delta_up = d_add_up(main_up, tail_up)

    # Lower bound on d1_min = s/3 - Delta/(6s)
    # Since s >= s_dn, s/3 >= s_dn/3 and Delta/(6s) <= Delta_up/(6*s_dn)
    d1_dn = d_sub_dn(d_div_dn(s_dn, Decimal(3)), d_div_up(Delta_up, d_mul_dn(Decimal(6), s_dn)))

    # Upper bound on t0 = 2s/7 <= 2/7
    t0_up = d_div_up(Decimal(2), Decimal(7))
    assert d1_dn > t0_up, f"d1_dn={d1_dn} <= t0_up={t0_up}"

    # Gap g >= (d1_dn - t0_up) / 6
    g_dn = d_div_dn(d_sub_dn(d1_dn, t0_up), Decimal(6))
    g2_dn = d_mul_dn(g_dn, g_dn)

    # Since (x + beta)/(x - t0)^2 is strictly decreasing in x > t0,
    # and we replaced t0 by t0_up >= t0 and d1 by d1_dn <= d1:
    # (d1 + sqrt(W2/2))/(d1 - t0)^2 <= (d1_dn + sqrt(Delta_up/2))/(d1_dn - t0_up)^2
    # Wait: check numerator! For decreasing psi(x) = (x+b)/(x-t0)^2, psi(d1) <= psi(d1_dn) = (d1_dn + b)/(d1_dn - t0)^2 <= (d1_dn + b)/(d1_dn - t0_up)^2!
    # Wait: we must use an UPPER bound on d1_dn in the numerator? No, d1_dn is a SPECIFIC fixed number <= d1!
    # So (d1_dn + sqrt(Delta_up/2)) * 36 * Delta_up / (d1_dn - t0_up)^2 is an EXACT upper bound!
    sqrt_half_Delta_up = d_sqrt_up(d_div_up(Delta_up, Decimal(2)))
    num_cut_up = d_mul_up(d_add_up(d1_dn, sqrt_half_Delta_up), Delta_up)
    cut_up = d_div_up(num_cut_up, g2_dn)

    # in_H = d1 - C_cut >= d1_dn - cut_up
    in_H_dn = d_sub_dn(d1_dn, cut_up)
    assert in_H_dn > 0, f"in_H_dn={in_H_dn} <= 0"

    # out_Hc <= (sqrt(Delta_up)/2 + cut_up)^2 / in_H_dn
    half_sqrt_Delta_up = d_div_up(d_sqrt_up(Delta_up), Decimal(2))
    sum_out_up = d_add_up(half_sqrt_Delta_up, cut_up)
    out_Hc_up = d_div_up(d_mul_up(sum_out_up, sum_out_up), in_H_dn)

    eta_tot_up = d_add_up(eta0, d_add_up(cut_up, out_Hc_up))
    thresh = Decimal(1) / Decimal(64)
    assert eta_tot_up < thresh, f"FAILED: eta_tot_up={eta_tot_up} >= 1/64={thresh}"
    return {
        "eta0": eta0,
        "M": M,
        "Delta_up": Delta_up,
        "d1_dn": d1_dn,
        "cut_up": cut_up,
        "out_Hc_up": out_Hc_up,
        "eta_tot_up": eta_tot_up,
        "thresh": thresh,
    }


def certify_c0_karpas(c0_str, eta0_str):
    """Certify that for 0 < eps <= c0, eta = 12*eps^2 + 4*x_-(eps)^2 <= eta0."""
    c0 = Decimal(c0_str)
    eta0 = Decimal(eta0_str)
    c0_sq = d_mul_up(c0, c0)
    # 1 - 32*c0^2 >= rad_dn
    rad_dn = d_sub_dn(Decimal(1), d_mul_up(Decimal(32), c0_sq))
    assert rad_dn > 0
    sqrt_rad_dn = d_sqrt_dn(rad_dn)
    # x_-(eps) = 8*eps^2 / (1 + sqrt(1 - 32*eps^2)) <= 8*c0^2 / (1 + sqrt_rad_dn)
    xm_up = d_div_up(d_mul_up(Decimal(8), c0_sq), d_add_dn(Decimal(1), sqrt_rad_dn))
    eta_up = d_add_up(
        d_mul_up(Decimal(12), c0_sq),
        d_mul_up(Decimal(4), d_mul_up(xm_up, xm_up)),
    )
    assert eta_up <= eta0, f"FAILED: eta_up={eta_up} > eta0={eta0}"
    return eta_up


def certify_c0_self_contained(c0_str, eta0_str):
    """Certify without Karpas Thm 1.3: rhs = 4*eps + 8*eps^2, eta = 4*eps^2 + 4*x_m^2 + rhs <= eta0."""
    c0 = Decimal(c0_str)
    eta0 = Decimal(eta0_str)
    c0_sq = d_mul_up(c0, c0)
    rhs_up = d_add_up(d_mul_up(Decimal(4), c0), d_mul_up(Decimal(8), c0_sq))
    rad_dn = d_sub_dn(Decimal(1), d_mul_up(Decimal(4), rhs_up))
    assert rad_dn > 0
    sqrt_rad_dn = d_sqrt_dn(rad_dn)
    # x_m = (rhs/2) / ((1 + sqrt(1 - 4*rhs))/2) = rhs / (1 + sqrt(1 - 4*rhs))
    xm_up = d_div_up(rhs_up, d_add_dn(Decimal(1), sqrt_rad_dn))
    eta_up = d_add_up(
        d_add_up(d_mul_up(Decimal(4), c0_sq), d_mul_up(Decimal(4), d_mul_up(xm_up, xm_up))),
        rhs_up,
    )
    assert eta_up <= eta0, f"FAILED: eta_up={eta_up} > eta0={eta0}"
    return eta_up


# ============================================================================
# Part 1: Exhaustive check on all union-closed families for n = 2, 3, 4
# ============================================================================
def gen_uc(n):
    N = 1 << n
    fams = []

    def dfs(idx, cur_mask, forbidden_mask):
        if idx == N:
            if cur_mask.bit_count() >= 2:
                fams.append(cur_mask)
            return
        if not (cur_mask & (1 << idx)):
            dfs(idx + 1, cur_mask, forbidden_mask | (1 << idx))
        if not (forbidden_mask & (1 << idx)):
            new_mask = cur_mask | (1 << idx)
            m = cur_mask
            while m:
                lsb = m & -m
                y = lsb.bit_length() - 1
                new_mask |= 1 << (idx | y)
                m ^= lsb
            if not (new_mask & forbidden_mask):
                dfs(idx + 1, new_mask, forbidden_mask)

    dfs(0, 0, 0)
    return fams


def fwht_exact(vec):
    """Exact Walsh-Hadamard transform over Q: f_hat(S) = 2^{-n} sum_x f(x) (-1)^{<x,S>}."""
    a = [Fraction(v) for v in vec]
    N = len(a)
    h = 1
    while h < N:
        for i in range(0, N, 2 * h):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return [x / N for x in a]


def check_uc_exhaustive():
    print("=== 1. Exhaustive UC check (n = 2, 3, 4) ===")
    for n in (2, 3, 4):
        N = 1 << n
        fams = gen_uc(n)
        max_C = 0
        slice_checked = 0
        for mask in fams:
            # f = 1_A, g = 1_F
            f_vec = [0 if (mask & (1 << x)) else 1 for x in range(N)]
            f_hat = fwht_exact(f_vec)
            alpha = Fraction(mask.bit_count(), N)
            mu = 1 - alpha
            eps = Fraction(1, 2) - alpha  # mu = 1/2 + eps

            # Compute D_i, U_i, delta_i
            D = [Fraction(0)] * n
            U = [Fraction(0)] * n
            for s in range(N):
                if mask & (1 << s):
                    continue
                for i in range(n):
                    if (s & (1 << i)) and (mask & (1 << (s ^ (1 << i)))):
                        D[i] += Fraction(1, N)
                    if not (s & (1 << i)) and (mask & (1 << (s | (1 << i)))):
                        U[i] += Fraction(1, N)
            delta = [D[i] - U[i] for i in range(n)]
            for i in range(n):
                assert delta[i] == -f_hat[1 << i], "delta_i != -f_hat({i})"

            # Karpas cover-set bound
            C_size = int(sum(D) * N)
            assert C_size <= (1 << (n - 1)), f"Karpas Thm 2 violated: {C_size}"
            if C_size > max_C:
                max_C = C_size

            # Exact Fourier-Boundary Identity:
            # 4(1/2 - sum D_i) + 2 sum delta_i(1 - 2 delta_i) + 4 sum_{|S|>=3} (|S|-2) f_hat(S)^2 = 8 eps^2
            w_ge3 = sum(
                (s.bit_count() - 2) * f_hat[s] * f_hat[s]
                for s in range(N)
                if s.bit_count() >= 3
            )
            lhs = (
                4 * (Fraction(1, 2) - sum(D))
                + 2 * sum(d * (1 - 2 * d) for d in delta)
                + 4 * w_ge3
            )
            rhs = 8 * eps * eps
            assert lhs == rhs, f"Exact identity mismatch: {lhs} != {rhs}"

            # Check Slice Stability Lemma on n >= 3 for coordinates (0, 1)
            if n >= 3:
                M_sub = 1 << (n - 2)
                c00 = sum(1 for x in range(N) if (mask & (1 << x)) and (x & 3) == 0)
                c11 = sum(1 for x in range(N) if (mask & (1 << x)) and (x & 3) == 3)
                if 16 * c00 >= 15 * M_sub and 4 * c11 >= 3 * M_sub:
                    slice_checked += 1
                    bias_rest = sum(
                        2 * sum(1 for x in range(N) if (mask & (1 << x)) and (x & (1 << j)))
                        - mask.bit_count()
                        for j in range(2, n)
                    )
                    assert bias_rest >= 0, f"Slice Stability Lemma failed: {bias_rest}"

        print(
            f"  n={n}: {len(fams)} UC families checked | exact identity: 0 errors | "
            f"max |C(F)|={max_C} <= {1<<(n-1)} | slice lemma hits={slice_checked}"
        )


# ============================================================================
# Part 2: Exact rational check of matrix identity (*)
# ============================================================================
def check_matrix_identity():
    print("=== 2. Exact rational check of matrix identity (*) ===")
    rng = random.Random(20261205)
    for trial in range(50):
        n = rng.randint(2, 8)
        C = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                v = Fraction(rng.randint(-5, 5), rng.randint(1, 4))
                C[i][j] = C[j][i] = v
        s = sum(C[i][j] ** 2 for i in range(n) for j in range(i + 1, n))
        d = [sum(C[i][j] ** 2 for j in range(n)) for i in range(n)]
        c4 = sum(C[i][j] ** 4 for i in range(n) for j in range(i + 1, n))
        C2 = [
            [sum(C[i][k] * C[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)
        ]
        W2 = 2 * sum(C2[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        W4 = Fraction(0)
        for a, b, c, dd in itertools.combinations(range(n), 4):
            term = C[a][b] * C[c][dd] + C[a][c] * C[b][dd] + C[a][dd] * C[b][c]
            W4 += 4 * term * term
        lhs = 3 * sum(x * x for x in d) - 4 * c4
        rhs = 2 * s * s + Fraction(1, 2) * W2 - W4
        assert lhs == rhs, f"Trial {trial}: {lhs} != {rhs}"
    print("  50/50 exact rational symmetric zero-diagonal matrices verified (0 error).")


# ============================================================================
# Part 3: Exhaustive check of ALL even Boolean functions on K = 2, 3, 4, 5
# ============================================================================
def check_even_boolean_gap():
    print("=== 3. Exhaustive check of even Boolean functions (K = 2, 3, 4, 5) ===")
    for K in (2, 3, 4, 5):
        N = 1 << K
        half = N >> 1
        pure_deg2_count = 0
        min_non_deg2 = Fraction(10)
        # An even Boolean function is determined by its values on x in [0, half-1]
        # since x ^ (N-1) is the antipodal point (-z).
        for bits in range(1 << half):
            vec = [0] * N
            for x in range(half):
                val = 1 if (bits & (1 << x)) else -1
                vec[x] = val
                vec[x ^ (N - 1)] = val
            # Fast integer WHT (scaled by N)
            a = list(vec)
            h = 1
            while h < N:
                for i in range(0, N, 2 * h):
                    for j in range(i, i + h):
                        u, v = a[j], a[j + h]
                        a[j] = u + v
                        a[j + h] = u - v
                h *= 2
            non2_sq = sum(a[s] * a[s] for s in range(N) if s.bit_count() != 2)
            if non2_sq == 0:
                pure_deg2_count += 1
            else:
                val = Fraction(non2_sq, N * N)
                if val < min_non_deg2:
                    min_non_deg2 = val
        # Expected purely deg-2 count: 2*C(K,2) (±z_i z_j) + 3*8*C(K,4) (4-bent: 3 C_4's x 8 sign patterns)
        expected = 2 * (K * (K - 1) // 2) + (24 * (K * (K - 1) * (K - 2) * (K - 3) // 24) if K >= 4 else 0)
        assert pure_deg2_count == expected, f"K={K}: {pure_deg2_count} != {expected}"
        assert min_non_deg2 >= Fraction(1, 64), f"K={K}: min_non_deg2={min_non_deg2} < 1/64"
        print(
            f"  K={K} ({1<<half} even functions): purely deg-2 count = {pure_deg2_count} "
            f"(exact match), min nonzero ||B - B_2||_2^2 = {min_non_deg2} = {float(min_non_deg2):.6f}"
        )


# ============================================================================
# Part 4: Exhaustive check of all 8 sign patterns of 4-variable bent quadratics
# ============================================================================
def check_bent_non_uc():
    print("=== 4. Exhaustive check of all 8 sign patterns of 4-variable bent quadratics ===")
    count = 0
    for s1, s2, s3, s4 in itertools.product([-1, 1], repeat=4):
        if s1 * s2 * s3 * s4 != -1:
            continue
        count += 1
        S_B = set()
        for x in range(16):
            z = [1 - 2 * ((x >> i) & 1) for i in range(4)]
            val = (s1 * z[0] * z[1] + s2 * z[0] * z[2] + s3 * z[1] * z[3] + s4 * z[2] * z[3]) // 2
            assert val in (-1, 1)
            if val == 1:
                S_B.add(x)
        assert len(S_B) == 8
        witnesses = [(u, v, u | v) for u in S_B for v in S_B if (u | v) not in S_B]
        assert len(witnesses) >= 6
    assert count == 8
    print("  All 8/8 sign patterns verified non-union-closed (>= 6 witness pairs each).")


# ============================================================================
# Part 5: Outward-rounded 40-digit Decimal certifications
# ============================================================================
def check_certifications():
    print("=== 5. Outward-rounded 40-digit Decimal certifications ===")
    # Purely degree-2 stability at eta_0 = 3.22e-10 (with M = 90)
    res = certify_stability_eta0("3.22e-10", "90")
    print(f"  [PASS] Claim 3 (Purely Deg-2 Stability): eta_0 = {res['eta0']}, M = {res['M']}")
    print(f"         Delta_up   = {res['Delta_up']:.6e}")
    print(f"         d1_dn      = {res['d1_dn']:.10f}")
    print(f"         cut_up     = {res['cut_up']:.6e}")
    print(f"         out_Hc_up  = {res['out_Hc_up']:.6e}")
    print(f"         eta_tot_up = {res['eta_tot_up']:.8f} < 1/64 = {res['thresh']:.8f}")

    # Dense Frankl via Karpas Thm 1.3: c_0 = 5e-6 = 1/200,000
    eta_k = certify_c0_karpas("5e-6", "3.22e-10")
    print(f"  [PASS] Claim 4a (Dense Frankl w/ Karpas Thm 1.3): c_0 = 5e-6 (1/200,000) => eta_up = {eta_k:.6e} <= 3.22e-10")

    # 100% self-contained Dense Frankl (NO Karpas Thm 1.3): c_0^elem = 8e-11
    eta_sc = certify_c0_self_contained("8e-11", "3.22e-10")
    print(f"  [PASS] Claim 4b (100% Self-Contained Dense Frankl): c_0^elem = 8e-11 => eta_up = {eta_sc:.6e} <= 3.22e-10")


if __name__ == "__main__":
    check_uc_exhaustive()
    check_matrix_identity()
    check_even_boolean_gap()
    check_bent_non_uc()
    check_certifications()
    print("\nALL VERIFICATIONS AND 40-DIGIT INTERVAL CERTIFICATES PASSED.")
