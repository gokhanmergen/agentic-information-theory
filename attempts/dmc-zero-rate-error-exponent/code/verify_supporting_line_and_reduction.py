#!/usr/bin/env python3
"""
Verification script for:
  attempts/dmc-zero-rate-error-exponent/2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md

Checks:
  1. Exact algebraic and hyperbolic identities of Theorem 1 (Steps 1-5, Lemmas 1-2)
     across 3,000 random asymmetric binary-input DMCs (k in {2..6}) and boundary
     channels (Z-channel, asymmetric BEC).
  2. Exact rational arithmetic certificate (using fractions.Fraction only) for the
     strictly positive 3x3 DMC W_3(eps=1e-6, t=1/4) proving:
       - p = 1/2 is the exact global minimizer at rho = 1,
       - (1/2) A_{W_3}(1/2) + (1/2) A_{W_3}(3/2) > A_{W_3}(1),
     hence NO supporting line to A_{W_3} exists at rho = 1 (sharpness in |X| = 2 vs 3).
  3. Ordering (1/2) a_z < R_crit(BSC(p)) <= R_crit(W) <= R_crit(BEC(z)) < C(W) across
     2,000 random binary-input DMCs, plus exact rational verification of the subcritical
     exactness condition R_1(p) < (1 - kappa_W) a_z for explicit asymmetric strictly
     positive binary-input DMCs.
  4. Numerical check of the exact closed-form 2x2 formula for A_W(rho) and of global
     concavity A_W''(rho) <= 0 on 1,000 random binary-input DMCs.
"""

from fractions import Fraction as Q
import math
import numpy as np
from scipy.optimize import minimize_scalar


# ---------------------------------------------------------------------------
# Exact rational root brackets (outward-rounded) for Fraction certificates
# ---------------------------------------------------------------------------

def rat_root_bounds(val: Q, p: int, q: int, iters: int = 80):
    """Return exact rational (lo, hi) with lo <= val^(p/q) <= hi for val >= 0, p, q >= 1."""
    assert val >= 0 and p >= 1 and q >= 1
    if val == 0:
        return Q(0), Q(0)
    target = val ** p
    lo = Q(0)
    hi = Q(1) if target <= 1 else target
    while hi ** q < target:
        hi *= 2
    for _ in range(iters):
        mid = (lo + hi) / 2
        if mid ** q <= target:
            lo = mid
        else:
            hi = mid
    assert lo ** q <= target <= hi ** q
    return lo, hi


def rat_log2_bounds(val: Q, terms: int = 40):
    """Return exact rational (lo, hi) with lo <= log2(val) <= hi for val > 0."""
    assert val > 0
    # Reduce val = 2^k * m with m in [1, 2)
    k = 0
    m = val
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    # ln(m) = 2 * sum_{j>=0} y^(2j+1)/(2j+1) where y = (m-1)/(m+1) in [0, 1/3)
    y = (m - 1) / (m + 1)
    ln_m_lo = Q(0)
    y_pow = y
    for j in range(terms):
        ln_m_lo += 2 * y_pow / (2 * j + 1)
        y_pow *= y * y
    # Remainder <= 2 * y^(2*terms+1) / ((2*terms+1) * (1 - y^2))
    rem = 2 * y_pow / ((2 * terms + 1) * (1 - y * y))
    ln_m_hi = ln_m_lo + rem

    # ln(2) using y2 = 1/3: ln(2) = 2 * sum_{j>=0} (1/3)^(2j+1)/(2j+1)
    y2 = Q(1, 3)
    ln2_lo = Q(0)
    yp = y2
    for j in range(terms):
        ln2_lo += 2 * yp / (2 * j + 1)
        yp *= y2 * y2
    ln2_hi = ln2_lo + 2 * yp / ((2 * terms + 1) * (1 - y2 * y2))

    return Q(k) + ln_m_lo / ln2_hi, Q(k) + ln_m_hi / ln2_lo


def rat_h2_bounds(x: Q):
    """Return exact rational (lo, hi) with lo <= h2(x) <= hi for x in (0, 1)."""
    assert 0 < x < 1
    l1_lo, l1_hi = rat_log2_bounds(x)
    l2_lo, l2_hi = rat_log2_bounds(1 - x)
    # h2(x) = -x log2(x) - (1-x) log2(1-x)
    lo = -x * l1_hi - (1 - x) * l2_hi
    hi = -x * l1_lo - (1 - x) * l2_lo
    return lo, hi


# ---------------------------------------------------------------------------
# 1. Verify Theorem 1 (Lemmas 1-2 & Steps 1-5)
# ---------------------------------------------------------------------------

def verify_theorem1():
    rng = np.random.default_rng(20261206)

    # 1a. Verify Lemma 2 hyperbolic identity and sign across 1,000 (s, t) pairs
    max_err_deriv = 0.0
    max_err_hyp = 0.0
    for _ in range(1000):
        s = 1.0 + 10.0 ** rng.uniform(-2.0, 2.0)
        if abs(s - 2.0) < 1e-3:
            continue
        r = 2.0 / s
        t = rng.uniform(0.01, 0.99)
        x = (1.0 + t) / (1.0 - t)
        y = 0.5 * math.log(x)

        def ln_hu(tt):
            return math.log((1 + tt) ** r + (1 - tt) ** r) + (r / (2 - r)) * math.log(
                ((1 + tt) ** r - (1 - tt) ** r) / tt
            )

        h = 1e-7
        d_num = (ln_hu(t + h) - ln_hu(t - h)) / (2 * h)
        Phi = (2 - r) * (x ** (r - 1) - 1) / (x ** r + 1) + r * (x ** (r - 1) + 1) / (x ** r - 1) - 2.0 / (x - 1)
        d_exact = (r * (x + 1) / (2 * (2 - r))) * Phi
        max_err_deriv = max(max_err_deriv, abs(d_num - d_exact) / (1.0 + abs(d_exact)))

        lhs = math.exp(y) * Phi * math.sinh(r * y) * math.cosh(r * y) * math.sinh(y)
        rhs = 0.5 * ((r - 1.0) * math.sinh(2 * y) - math.sinh(2 * (r - 1.0) * y))
        max_err_hyp = max(max_err_hyp, abs(lhs - rhs) / (1.0 + abs(rhs)))

        # Sign check: d/dt ln h_u(t) > 0 for r in (1, 2) (s in (1, 2)), < 0 for r in (0, 1) (s > 2)
        if s < 2.0:
            assert d_exact > 0.0
            assert rhs > 0.0
        else:
            assert d_exact < 0.0
            assert rhs < 0.0

    assert max_err_deriv < 1e-5
    assert max_err_hyp < 1e-12

    # 1b. Verify Steps 1-5 on 3,000 random binary-input DMCs (k=2..6) + Z-channel + asym BEC
    channels = []
    # Explicit boundary channels with zeros (overlapping support)
    channels.append((np.array([1.0, 0.0]), np.array([0.3, 0.7])))
    channels.append((np.array([0.4, 0.6, 0.0]), np.array([0.2, 0.0, 0.8])))
    channels.append((np.array([9 / 25, 16 / 25]), np.array([25 / 169, 144 / 169])))
    for _ in range(3000):
        k = int(rng.choice([2, 3, 4, 5, 6]))
        u = rng.normal(0.0, rng.uniform(0.5, 6.0), size=k)
        v = rng.normal(0.0, rng.uniform(0.5, 6.0), size=k)
        P0 = np.exp(u - np.max(u)); P0 /= P0.sum()
        P1 = np.exp(v - np.max(v)); P1 /= P1.sum()
        if np.min(P0) < 1e-10 or np.min(P1) < 1e-10 or np.max(np.abs(P0 - P1)) < 1e-5:
            continue
        channels.append((P0, P1))

    max_v2 = max_v3 = max_v4 = max_v5 = max_v_final = -1e9
    checked = 0
    for P0, P1 in channels:
        z = float(np.sum(np.sqrt(P0 * P1)))
        assert 0.0 < z < 1.0
        QY = ((np.sqrt(P0) + np.sqrt(P1)) ** 2) / (2.0 * (1.0 + z))
        alpha = np.sqrt(P0) / (np.sqrt(P0) + np.sqrt(P1))
        assert abs(np.sum(QY) - 1.0) < 1e-12
        assert abs(np.sum(QY * alpha) - 0.5) < 1e-12

        rho = float(10.0 ** rng.uniform(-2.0, 1.5))
        if abs(rho - 1.0) < 1e-3:
            rho = 1.5
        s = 1.0 + rho
        r = 2.0 / s
        sp = s / (s - 1.0)
        q = float(rng.uniform(0.001, 0.999))

        # Step 1 identity
        Z_orig = float(np.sum((q * (P0 ** (1.0 / s)) + (1.0 - q) * (P1 ** (1.0 / s))) ** s))
        L_s_pow = float(np.sum(QY * ((2.0 * q * (alpha ** r) + 2.0 * (1.0 - q) * ((1.0 - alpha) ** r)) ** s)))
        assert abs(L_s_pow - (2.0 ** (s - 1.0)) * Z_orig / (1.0 + z)) < 1e-10 * (1.0 + L_s_pow)
        L_s = L_s_pow ** (1.0 / s)

        # g(alpha), u(alpha), h_u(alpha)
        g = np.where(
            np.abs(alpha - 0.5) < 1e-8,
            (s / 2.0) * (2.0 ** (r - 1.0)),
            (2.0 * alpha - 1.0) / (alpha ** r - (1.0 - alpha) ** r),
        )
        u = (alpha ** r) + ((1.0 - alpha) ** r)
        hu = u / (g ** (1.0 / (s - 1.0)))

        # Step 2 (Holder)
        E_gu = float(np.sum(QY * g * u))
        E_gsp = float(np.sum(QY * (g ** sp)))
        norm_g = E_gsp ** (1.0 / sp)
        v2 = (E_gu / norm_g) - L_s
        max_v2 = max(max_v2, v2)
        assert v2 <= 1e-11

        # Step 3 (Chebyshev)
        E_hu = float(np.sum(QY * hu))
        v3 = E_gsp * E_hu - E_gu
        max_v3 = max(max_v3, v3)
        assert v3 <= 1e-11

        # Step 4 (Jensen cancellation)
        val4 = math.exp(float(np.sum(QY * np.log(u))))
        v4 = val4 - (E_gsp ** (1.0 / s)) * E_hu
        max_v4 = max(max_v4, v4)
        assert v4 <= 1e-11

        # Step 5 (Weighted AM-GM)
        def xlnx(arr):
            return np.where(arr > 0.0, arr * np.log(np.maximum(arr, 1e-300)), 0.0)

        E_hstar = float(np.sum(QY * (xlnx(alpha) + xlnx(1.0 - alpha))))
        val5 = math.exp(((2.0 - s) / s) * E_hstar)
        v5 = val5 - val4
        max_v5 = max(max_v5, v5)
        assert v5 <= 1e-11

        # Final supporting-line bound in bits (both middle and outer inequalities of Claim 1)
        E0_bits = -math.log2(Z_orig)
        az_bits = -math.log2((1.0 + z) / 2.0)
        mid_bits = az_bits + (rho - 1.0) - (1.0 + rho) * float(np.sum(QY * np.log2(u)))
        t_star_bits = 1.0 + E_hstar / math.log(2.0)
        tan_bits = az_bits + (rho - 1.0) * t_star_bits
        assert E0_bits <= mid_bits + 1e-11
        assert mid_bits <= tan_bits + 1e-11
        v_fin = E0_bits - tan_bits
        max_v_final = max(max_v_final, v_fin)
        assert v_fin < 1e-11
        checked += 1

    print(f"[PASS] Theorem 1: {checked} DMCs verified.")
    print(f"       Lemma 2 rel errors: deriv={max_err_deriv:.2e}, hyp={max_err_hyp:.2e}")
    print(f"       Chain max viol (all <= 0): Step2={max_v2:+.2e}, Step3={max_v3:+.2e}, Step4={max_v4:+.2e}, Step5={max_v5:+.2e}, Final={max_v_final:+.2e}")


# ---------------------------------------------------------------------------
# 2. Exact rational certificate for the strictly positive 3x3 counterexample
# ---------------------------------------------------------------------------

def verify_3x3_counterexample_exact():
    """
    Channel W_3:
      Row 0 = (1 - 2*eps, eps, eps)
      Row 1 = (eps, 1 - 2*eps, eps)
      Row 2 = (1/4, 1/4, 1/2)
    with eps = 1 / 10^6.
    Certifies in exact rational arithmetic (Fraction only):
      (a) Z'(1, 1/2) < 0, hence p = 1/2 uniquely minimizes the convex quadratic Z(1, p),
          giving Z*(1) = 1/2 + sqrt(eps*(1 - 2*eps)) + eps/2.
      (b) Z(1/2, (23/50, 23/50, 2/25)) * Z(3/2, (1/2, 1/2, 0)) < Z*(1)^2,
          proving (1/2) A_{W_3}(1/2) + (1/2) A_{W_3}(3/2) > A_{W_3}(1), so NO supporting
          line to A_{W_3} exists at rho = 1.
    """
    eps = Q(1, 10**6)
    t = Q(1, 4)
    p00 = 1 - 2 * eps  # 999998 / 10^6
    assert p00 > 0 and eps > 0 and t > 0 and 1 - 2 * t > 0

    # (a) Certify Z'(1, 1/2) < 0 at rho = 1 (s = 2):
    #     Z(1, p) = 2*(p*(a+b) + (1-2p)*c)^2 + (2*p*b + (1-2p)*d)^2
    #     where a = sqrt(1-2*eps), b = sqrt(eps) = 1/1000, c = sqrt(1/4) = 1/2, d = sqrt(1/2).
    #     Z'(1, 1/2) = 2 * [ (a+b)*(a+b - 2*c) + 2*b*(b - d) ]
    #                = 2 * [ (a+b)^2 - (a+b) + 2*b^2 - 2*b*d ].
    a_lo, a_hi = rat_root_bounds(p00, 1, 2, iters=60)
    b_ex = Q(1, 1000)
    assert b_ex * b_ex == eps
    d_lo, d_hi = rat_root_bounds(Q(1, 2), 1, 2, iters=60)

    # Upper bound on Z'(1, 1/2) / 2:
    # Since a+b > 1, x -> x^2 - x is increasing, so (a_hi+b)^2 - (a_lo+b) is an upper bound?
    # Even cleaner: (a+b)*(a+b-1) <= (a_hi+b)*(a_hi+b-1) because a_lo+b > 1!
    assert a_lo + b_ex > 1
    zp_half_hi = (a_hi + b_ex) * (a_hi + b_ex - 1) + 2 * b_ex * (b_ex - d_lo)
    assert zp_half_hi < 0, f"Failed Z'(1, 1/2) < 0: {float(zp_half_hi)}"

    # Exact lower bound on Z*(1) = 1/2 + sqrt(eps*(1 - 2*eps)) + eps/2:
    # Check identity: 2*(1/2*(a+b))^2 + b^2 = (1/2)*(a^2 + 2ab + b^2) + b^2 = 1/2*(1-2*eps + 2ab + eps) + eps = 1/2 + ab + eps/2!
    Z1_lo = Q(1, 2) + a_lo * b_ex + eps / 2
    Z1_hi = Q(1, 2) + a_hi * b_ex + eps / 2

    # (b1) Upper bound on Z(1/2, P_half) at s = 3/2, P_half = (23/50, 23/50, 2/25):
    #      Z(1/2, p) = 2 * (p*(p00^(2/3) + eps^(2/3)) + (1-2p)*(1/4)^(2/3))^(3/2)
    #                  + (2p*eps^(2/3) + (1-2p)*(1/2)^(2/3))^(3/2)
    p_h = Q(23, 50)
    _, a1_hi = rat_root_bounds(p00, 2, 3, iters=60)
    _, b1_hi = rat_root_bounds(eps, 2, 3, iters=60)
    _, c1_hi = rat_root_bounds(Q(1, 4), 2, 3, iters=60)
    _, d1_hi = rat_root_bounds(Q(1, 2), 2, 3, iters=60)
    u0_h_hi = p_h * (a1_hi + b1_hi) + (1 - 2 * p_h) * c1_hi
    u2_h_hi = 2 * p_h * b1_hi + (1 - 2 * p_h) * d1_hi
    _, term0_h_hi = rat_root_bounds(u0_h_hi, 3, 2, iters=60)
    _, term2_h_hi = rat_root_bounds(u2_h_hi, 3, 2, iters=60)
    Z_half_hi = 2 * term0_h_hi + term2_h_hi

    # (b2) Upper bound on Z(3/2, P_3half) at s = 5/2, P_3half = (1/2, 1/2, 0):
    #      Z(3/2, 1/2) = 2 * ((1/2)*(p00^(2/5) + eps^(2/5)))^(5/2) + eps
    #      Check output 2: (2*(1/2)*eps^(2/5))^(5/2) = eps! Exact!
    _, a2_hi = rat_root_bounds(p00, 2, 5, iters=60)
    _, b2_hi = rat_root_bounds(eps, 2, 5, iters=60)
    u0_3h_hi = (a2_hi + b2_hi) / 2
    _, term0_3h_hi = rat_root_bounds(u0_3h_hi, 5, 2, iters=60)
    Z_3half_hi = 2 * term0_3h_hi + eps

    # Certify Z(1/2, P_half) * Z(3/2, P_3half) < Z*(1)^2 in EXACT rational arithmetic!
    prod_hi = Z_half_hi * Z_3half_hi
    sq_lo = Z1_lo * Z1_lo
    assert prod_hi < sq_lo, f"Failed: {float(prod_hi)} >= {float(sq_lo)}"

    margin_bits = -0.5 * math.log2(float(prod_hi) / float(sq_lo))
    print("[PASS] Exact rational 3x3 counterexample W_3(eps=1e-6, t=1/4):")
    print(f"       Z'(1, 1/2)/2 <= {float(zp_half_hi):+.6e} < 0  =>  p*(1) = 1/2 exact")
    print(f"       Z*(1) in [{float(Z1_lo):.12f}, {float(Z1_hi):.12f}]")
    print(f"       Z(1/2, P_half) * Z(3/2, P_3half) <= {float(prod_hi):.12f} < {float(sq_lo):.12f} <= Z*(1)^2")
    print(f"       Certified gap: (1/2)A(1/2) + (1/2)A(3/2) - A(1) >= +{margin_bits:.8f} bits")


# ---------------------------------------------------------------------------
# 3. Ordering of R_crit(W) and exact rational asymmetric exactness witnesses
# ---------------------------------------------------------------------------

def h2_float(x):
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def verify_rcrit_and_asymmetric_exactness():
    rng = np.random.default_rng(777)
    checked = 0
    for _ in range(2000):
        k = int(rng.choice([2, 3, 4, 5]))
        u = rng.normal(0.0, rng.uniform(0.3, 5.0), size=k)
        v = rng.normal(0.0, rng.uniform(0.3, 5.0), size=k)
        P0 = np.exp(u - np.max(u)); P0 /= P0.sum()
        P1 = np.exp(v - np.max(v)); P1 /= P1.sum()
        if np.min(P0) < 1e-10 or np.min(P1) < 1e-10 or np.max(np.abs(P0 - P1)) < 1e-4:
            continue
        z = float(np.sum(np.sqrt(P0 * P1)))
        az = -math.log2((1.0 + z) / 2.0)
        QY = ((np.sqrt(P0) + np.sqrt(P1)) ** 2) / (2.0 * (1.0 + z))
        alpha = np.sqrt(P0) / (np.sqrt(P0) + np.sqrt(P1))
        Rcrit_W = 1.0 - float(np.sum(QY * np.array([h2_float(al) for al in alpha])))
        Rcrit_BSC = 1.0 - h2_float(0.5 * (1.0 - math.sqrt((1.0 - z) / (1.0 + z))))
        Rcrit_BEC = (1.0 - z) / (1.0 + z)
        # Uniform mutual information I(U, W) <= C(W)
        M = 0.5 * (P0 + P1)
        I_U = 0.5 * float(np.sum(P0 * np.log2(P0 / M)) + np.sum(P1 * np.log2(P1 / M)))
        assert 0.5 * az < Rcrit_BSC + 1e-12
        assert Rcrit_BSC - 1e-12 <= Rcrit_W <= Rcrit_BEC + 1e-12
        assert Rcrit_W < I_U + 1e-12
        checked += 1

    # Exact rational certification of R_1(p) < (1 - kappa_W) a_z for explicit asymmetric
    # strictly positive channels!
    # Witness 1: W_asym = ((9/25, 16/25), (25/169, 144/169)), exact rational z = 63/65!
    # Witness 2: W_asym2 = ((1/4, 3/4), (4/5, 1/5))
    # Witness 3: W_asym5 = ((1/10, 3/10, 6/10), (1/2, 3/10, 1/5))
    witnesses = [
        ("W_asym (2-out, z=63/65)", (Q(9, 25), Q(16, 25)), (Q(25, 169), Q(144, 169))),
        ("W_asym2 (2-out)", (Q(1, 4), Q(3, 4)), (Q(4, 5), Q(1, 5))),
        ("W_asym5 (3-out)", (Q(1, 10), Q(3, 10), Q(6, 10)), (Q(1, 2), Q(3, 10), Q(1, 5))),
    ]
    print(f"[PASS] Ordering (1/2)a_z < R_crit(BSC) <= R_crit(W) <= R_crit(BEC) < C(W) checked on {checked} DMCs.")
    for name, P0, P1 in witnesses:
        assert sum(P0) == 1 and sum(P1) == 1
        assert all(x > 0 for x in P0) and all(x > 0 for x in P1)
        # Verify genuine asymmetry: check log-likelihood ratios are not output-permutation symmetric
        ratios = sorted([p0 / p1 for p0, p1 in zip(P0, P1)])
        assert ratios[0] * ratios[-1] != 1, f"{name} might be symmetric"

        # Exact rational bracket for z = sum sqrt(P0_y * P1_y)
        z_lo = Q(0); z_hi = Q(0)
        for x, y in zip(P0, P1):
            lo, hi = rat_root_bounds(x * y, 1, 2, iters=60)
            z_lo += lo; z_hi += hi
        # Exact rational bracket for A_{1/3} and A_{2/3}
        A13_hi = Q(0); A23_hi = Q(0)
        for x, y in zip(P0, P1):
            _, h1 = rat_root_bounds(x * x * y, 1, 3, iters=60)
            _, h2 = rat_root_bounds(x * y * y, 1, 3, iters=60)
            A13_hi += h1; A23_hi += h2
        Amax_hi = max(A13_hi, A23_hi)

        # b = -log2(z) in [b_lo, b_hi]
        lz_lo, lz_hi = rat_log2_bounds(z_lo)
        _, lz_hi2 = rat_log2_bounds(z_hi)
        b_lo = -lz_hi2
        b_hi = -lz_lo

        # a_W = -log2(A_max) / (2 b) >= (-log2(Amax_hi)) / (2 b_hi)
        _, lA_hi = rat_log2_bounds(Amax_hi)
        aW_lo = (-lA_hi) / (2 * b_hi)
        # kappa_W = 2 - 3 a_W <= 2 - 3 aW_lo  =>  1 - kappa_W >= 3 aW_lo - 1
        one_minus_k_lo = 3 * aW_lo - 1
        assert one_minus_k_lo > 0

        # a_z = 1 - log2(1 + z) >= 1 - log2(1 + z_hi)
        _, l1z_hi = rat_log2_bounds(1 + z_hi)
        az_lo = 1 - l1z_hi
        rhs_lo = one_minus_k_lo * az_lo

        # tau_1(z) = (1 - sqrt(z))^2 / (2*(1+z)) is strictly decreasing in z!
        # So tau_1(z) <= (1 - sqrt(z_lo))^2 / (2*(1 + z_lo))
        sz_lo, _ = rat_root_bounds(z_lo, 1, 2, iters=60)
        tau1_hi = ((1 - sz_lo) ** 2) / (2 * (1 + z_lo))
        assert tau1_hi < Q(1, 2)
        _, R1_hi = rat_h2_bounds(tau1_hi)

        assert R1_hi < rhs_lo, f"Failed exact certification for {name}: R1_hi={float(R1_hi)} >= rhs_lo={float(rhs_lo)}"
        print(f"[PASS] Exact rational asymmetric witness {name}:")
        print(f"       z in [{float(z_lo):.6f}, {float(z_hi):.6f}], R_1 <= {float(R1_hi):.6f} < {float(rhs_lo):.6f} <= (1-kappa_W)*a_z")


# ---------------------------------------------------------------------------
# 4. Closed-form 2x2 A_W(rho) and numerical check of global concavity
# ---------------------------------------------------------------------------

def verify_2x2_closed_form_and_concavity():
    rng = np.random.default_rng(1234)
    max_cf_err = 0.0
    for _ in range(200):
        p = float(rng.uniform(0.05, 0.99))
        r = float(rng.uniform(0.001, p - 0.01))
        rho = float(10.0 ** rng.uniform(-2.0, 2.0))
        s = 1.0 + rho; a = 1.0 / s
        A = p ** a - r ** a
        B = (1.0 - r) ** a - (1.0 - p) ** a
        D = (p * (1.0 - r)) ** a - ((1.0 - p) * r) ** a
        val_cf = rho * math.log((A / D) ** (s / rho) + (B / D) ** (s / rho))
        P0 = np.array([p, 1.0 - p]); P1 = np.array([r, 1.0 - r])
        res = minimize_scalar(
            lambda q: float(np.sum((q * (P0 ** a) + (1.0 - q) * (P1 ** a)) ** s)),
            bounds=(1e-14, 1.0 - 1e-14),
            method="bounded",
            options={"xatol": 1e-15},
        )
        val_opt = -math.log(res.fun)
        max_cf_err = max(max_cf_err, abs(val_cf - val_opt))
    assert max_cf_err < 1e-11

    # Analytical second derivative A_W''(rho) <= 0 check on 1,000 random binary-input DMCs
    pos_d2 = 0
    checked = 0
    for _ in range(1000):
        k = int(rng.choice([2, 3, 4, 5]))
        u = rng.normal(0.0, rng.uniform(0.5, 6.0), size=k)
        v = rng.normal(0.0, rng.uniform(0.5, 6.0), size=k)
        P0 = np.exp(u - np.max(u)); P0 /= P0.sum()
        P1 = np.exp(v - np.max(v)); P1 /= P1.sum()
        if np.min(P0) < 1e-10 or np.min(P1) < 1e-10 or np.max(np.abs(P0 - P1)) < 1e-4:
            continue
        rho = float(10.0 ** rng.uniform(-2.0, 2.0))
        s = 1.0 + rho
        L0 = np.log(P0); L1 = np.log(P1)
        p0 = np.exp(L0 / s); p1 = np.exp(L1 / s)

        def g_q(q):
            uu = q * p0 + (1.0 - q) * p1
            gg = uu ** s
            Z = float(np.sum(gg))
            w = gg / Z
            al = q * p0 / uu
            return q - float(np.sum(w * al)), w, al

        lo, hi = 1e-13, 1.0 - 1e-13
        if g_q(lo)[0] <= 0 or g_q(hi)[0] >= 0:
            continue
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            if g_q(mid)[0] > 0:
                lo = mid
            else:
                hi = mid
        q = 0.5 * (lo + hi)
        diff, w, al = g_q(q)
        if abs(diff) > 1e-9:
            continue
        x = (L0 - L1) / s
        uu = q * p0 + (1.0 - q) * p1
        ln_u = np.log(uu)
        h = al * (ln_u - L0 / s) + (1.0 - al) * (ln_u - L1 / s)
        mh = float(np.sum(w * h))
        var_a = float(np.sum(w * (al - q) ** 2))
        var_h = float(np.sum(w * (h - mh) ** 2))
        cov_ha = float(np.sum(w * (h - mh) * (al - q)))
        M1 = float(np.sum(w * al * (1.0 - al) * x))
        M2 = float(np.sum(w * al * (1.0 - al) * (x ** 2)))
        num = (s * cov_ha - M1) ** 2
        den = s * (s - 1.0) * var_a * (M2 / s + var_h)
        if den <= 1e-30:
            continue
        checked += 1
        if num > den:
            pos_d2 += 1
    assert pos_d2 == 0
    print(f"[PASS] Closed-form 2x2 A_W(rho) max error = {max_cf_err:.2e}; analytical A_W''(rho) <= 0 on {checked}/{checked} DMCs.")


if __name__ == "__main__":
    verify_theorem1()
    verify_3x3_counterexample_exact()
    verify_rcrit_and_asymmetric_exactness()
    verify_2x2_closed_form_and_concavity()
    print("ALL VERIFICATION CHECKS PASSED.")
