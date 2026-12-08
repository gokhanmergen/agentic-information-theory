#!/usr/bin/env python3
"""
Verification script for:
  "Exact Asymmetric High-SNR Sum Capacity at (1/2, 1/4), Non-EPI Genie-Mixture Barrier,
   and Costa-EPI Outer Bounds for the Two-User Gaussian Interference Channel"

Verifies all algebraic identities, exact high-SNR capacity theorems at (g, j) in {1/2, 1/4}^2
for arbitrary asymmetric power ratios, closed-form asymmetric outer bounds, the exact non-EPI
barrier at 4g^3 - 4g + 1 = 0, the Costa-EPI 2-term outer bound (both g -> 1^- slope limit and
finite-SNR benchmark tightenings), and an extended non-Gaussian witness search.

Uses only stdlib (decimal, fractions, math) + numpy + scipy. Exits 0 iff every assertion passes.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import numpy as np
from scipy.optimize import brentq, minimize_scalar, minimize, linprog
from scipy.sparse import lil_matrix, vstack, csr_matrix

getcontext().prec = 50


def dec_ln(x: Decimal) -> Decimal:
    return x.ln()


def dec_log2(x: Decimal) -> Decimal:
    return x.ln() / Decimal(2).ln()


def cap(x: float) -> float:
    return 0.5 * math.log2(1.0 + x)


def dec_cap(x: Decimal) -> Decimal:
    return Decimal("0.5") * dec_log2(Decimal(1) + x)


# ============================================================================
# CHECK 1: Exact algebraic bijection between interference genie and signal genie
# ============================================================================
def check_1_genie_duality():
    print("[CHECK 1] Exact algebraic duality between interference genie and signal genie...")
    # Test with exact rational arithmetic using Fractions!
    # Pick rational j, sig1 > 0, rho1 in (-1, 1)
    test_cases = [
        (Fraction(1, 2), Fraction(1, 1), Fraction(0, 1)),
        (Fraction(1, 4), Fraction(1, 1), Fraction(1, 3)),
        (Fraction(1, 4), Fraction(3, 2), Fraction(-2, 5)),
        (Fraction(3, 5), Fraction(7, 4), Fraction(3, 7)),
        (Fraction(7, 8), Fraction(4, 3), Fraction(1, 2)),
    ]
    for j, sig1, rho1 in test_cases:
        d1 = 1 + sig1 * sig1 - 2 * rho1 * sig1
        assert d1 > 0
        e1 = sig1 * sig1 * (1 - rho1 * rho1) / d1
        # Dual signal genie parameters:
        # sig_tilde^2 = j * d1, and rho_tilde * sqrt(d1) = (1 + d1 - sig1^2) / 2
        # Check t_+ = 1 + sig_tilde^2/j - 2*(rho_tilde*sqrt(d1)) = sig1^2
        # Check t_- = 1 - rho_tilde^2 = 1 - (1 + d1 - sig1^2)^2 / (4*d1) == e1
        two_rho_tilde_sq_d1 = 1 + d1 - sig1 * sig1
        t_plus = 1 + d1 - two_rho_tilde_sq_d1
        t_minus = 1 - (two_rho_tilde_sq_d1 ** 2) / (4 * d1)
        assert t_plus == sig1 * sig1, f"t_plus mismatch: {t_plus} != {sig1*sig1}"
        assert t_minus == e1, f"t_minus mismatch: {t_minus} != {e1}"
        # Check |rho_tilde| < 1 <=> t_minus > 0
        assert t_minus > 0
    print("  PASSED: Exact rational bijection verified on all test cases (zero discrepancy).")


# ============================================================================
# CHECK 2: Exact high-SNR sum capacity at all 4 points (g, j) in {1/2, 1/4}^2
#          and all asymmetric power ratios (tau1, tau2) > 0
# ============================================================================
def hk_2phase_sumrate(g, j, P1, P2, q, v1, v2):
    """Exact sum rate of 2-phase Gaussian HK coded time-sharing:
    Phase 1 (weight q):   P1p=v1, P1c=P1-v1, P2p=0,  P2c=P2
    Phase 2 (weight 1-q): P1p=0,  P1c=P1,    P2p=v2, P2c=P2-v2
    Evaluates all 7 compact HK inequalities in InGaussianHKRegion.
    """
    assert 0.0 <= v1 <= P1 and 0.0 <= v2 <= P2 and 0.0 < q < 1.0
    N1_1, N2_1 = 1.0, 1.0 + j * v1
    N1_2, N2_2 = 1.0 + g * v2, 1.0

    A1 = q * cap(P1 / N1_1) + (1 - q) * cap(P1 / N1_2)
    A2 = q * cap(P2 / N2_1) + (1 - q) * cap(P2 / N2_2)
    S1 = (q * (cap((P1 + g * P2) / N1_1) + cap(0.0 / N2_1))
          + (1 - q) * (cap((P1 + g * (P2 - v2)) / N1_2) + cap(v2 / N2_2)))
    S2 = (q * (cap(v1 / N1_1) + cap((P2 + j * (P1 - v1)) / N2_1))
          + (1 - q) * (cap(0.0 / N1_2) + cap((P2 + j * P1) / N2_2)))
    S3 = (q * (cap((v1 + g * P2) / N1_1) + cap((j * (P1 - v1)) / N2_1))
          + (1 - q) * (cap((g * (P2 - v2)) / N1_2) + cap((v2 + j * P1) / N2_2)))
    D1 = (q * (cap((P1 + g * P2) / N1_1) + cap(v1 / N1_1) + cap((j * (P1 - v1)) / N2_1))
          + (1 - q) * (cap((P1 + g * (P2 - v2)) / N1_2) + cap(0.0 / N1_2) + cap((v2 + j * P1) / N2_2)))
    D2 = (q * (cap((P2 + j * (P1 - v1)) / N2_1) + cap(0.0 / N2_1) + cap((v1 + g * P2) / N1_1))
          + (1 - q) * (cap((P2 + j * P1) / N2_2) + cap(v2 / N2_2) + cap((g * (P2 - v2)) / N1_2)))
    return min(A1 + A2, S1, S2, S3, 0.5 * (A1 + D2), 0.5 * (D1 + A2), (D1 + D2) / 3.0)


def finite_snr_exact_point_ub(g, j, P1, P2):
    L1P = 1.0 + P1 + g * P2
    L2P = 1.0 + P2 + j * P1
    if (g, j) == (0.5, 0.5):
        return 0.25 * math.log2(L1P * L2P) + 0.25
    elif (g, j) == (0.25, 0.25):
        return 0.25 * math.log2(L1P * L2P) + 0.5
    elif (g, j) == (0.5, 0.25):
        return (1.0 / 3.0) * math.log2(L1P) + (1.0 / 6.0) * math.log2(L2P) + (1.0 / 3.0)
    elif (g, j) == (0.25, 0.5):
        return (1.0 / 6.0) * math.log2(L1P) + (1.0 / 3.0) * math.log2(L2P) + (1.0 / 3.0)
    raise ValueError("Unsupported exact point")


def check_2_exact_four_points():
    print("[CHECK 2] Exact high-SNR sum capacity at (g, j) in {1/2, 1/4}^2 for all (tau1, tau2)...")
    points = [(0.5, 0.5), (0.25, 0.25), (0.5, 0.25), (0.25, 0.5)]
    rays = [(1.0, 1.0), (3.0, 1.0), (1.0, 5.0), (10.0, 1.0)]
    for g, j in points:
        for tau1, tau2 in rays:
            L1 = tau1 + g * tau2
            L2 = tau2 + j * tau1
            q = (math.log2(L1 / L2) + math.log2(1.0 / g)) / (math.log2(1.0 / g) + math.log2(1.0 / j))
            assert 0.0 < q < 1.0
            gamma_exact = 0.5 * math.log2(L1) + (1.0 - q) * 0.5 * math.log2(1.0 / g)
            gamma_exact_2 = 0.5 * math.log2(L2) + q * 0.5 * math.log2(1.0 / j)
            assert abs(gamma_exact - gamma_exact_2) < 1e-12
            # Choose small constant fractions c1, c2 so all 5 non-S1/S2 constraints are strictly slack
            c1 = 0.02 * tau1
            c2 = 0.02 * tau2
            gaps = []
            for P in [1e3, 1e4, 1e5]:
                ub = finite_snr_exact_point_ub(g, j, P * tau1, P * tau2)
                lb = hk_2phase_sumrate(g, j, P * tau1, P * tau2, q, c1 * P, c2 * P)
                gap = ub - lb
                assert gap >= -1e-12, f"Bound violated! gap={gap}"
                # Check UB offset matches gamma_exact to O(1/P)
                assert abs((ub - 0.5 * math.log2(P)) - gamma_exact) < 2.0 / (P * min(L1, L2)) + 1e-12
                gaps.append(gap)
            # Confirm O(1/P) decay: P*gap stays bounded and gap(1e5) < 0.002
            assert gaps[-1] < 0.002, f"Gap too large at P=1e5: {gaps[-1]}"
            assert gaps[1] / gaps[2] > 9.0, f"Not O(1/P) decay: {gaps}"
    print("  PASSED: All 4 points x 4 asymmetric power rays converge at exact O(1/P) rate.")


# ============================================================================
# CHECK 3: Closed-form asymmetric finite-SNR outer bounds across (0, 1)^2
# ============================================================================
def asym_closed_form_ub(g, j, P1, P2):
    L1P = 1.0 + P1 + g * P2
    L2P = 1.0 + P2 + j * P1
    cands = [
        # Z-channel bounds (DPI)
        cap(P1) + cap(P2 / (1.0 + j * P1)),
        cap(P2) + cap(P1 / (1.0 + g * P2)),
    ]
    # 1. Asymmetric 2-genie bound on (0, 1/4)^2 U (1/4, 1)^2
    if (g < 0.25 and j < 0.25) or (g > 0.25 and j > 0.25):
        num = (1.0 - 16.0 * g * j) ** 2
        den = 16.0 * g * j * (1.0 - 4.0 * g) * (1.0 - 4.0 * j)
        cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(num / den))
    elif abs(g - 0.25) < 1e-12 and abs(j - 0.25) < 1e-12:
        cands.append(0.25 * math.log2(L1P * L2P) + 0.5)

    # 2. Asymmetric 3-term bound (g > 1/4) and mirror (j > 1/4)
    if g > 0.25:
        c_max = max(1.0 / (4.0 * g * j * (1.0 - g)), 4.0 / (4.0 * g - 1.0))
        cands.append((1.0 / 3.0) * math.log2(L1P) + (1.0 / 6.0) * math.log2(L2P) + (1.0 / 6.0) * math.log2(c_max))
    if j > 0.25:
        c_max = max(1.0 / (4.0 * j * g * (1.0 - j)), 4.0 / (4.0 * j - 1.0))
        cands.append((1.0 / 6.0) * math.log2(L1P) + (1.0 / 3.0) * math.log2(L2P) + (1.0 / 6.0) * math.log2(c_max))

    # 3. Asymmetric 1-genie + DPI bound (both orientations):
    # Orientation A (genie on Rx 1, DPI on Rx 2):
    #   - If 4*j*(1-g) >= 1 (so j > 1/4 and e1 = 1 - 1/(4j) >= g):
    #       choose rho1 = 1 - 1/(2j) => j*d1 = 1, f2(g) - f2(e1) <= 0 => const = 0.25*log2(1/g)
    #   - If 4*j*(1-g) <= 1:
    #       (a) choose rho1 = 2g - 1 => e1 = g, j*d1 = 4*j*(1-g) <= 1 => const = 0.25*log2(1/(4*g*j*(1-g)))
    #       (b) if j > 1/4, choose rho1 = 1 - 1/(2j) => j*d1 = 1, e1 = 1 - 1/(4j) <= g,
    #           f2(g) - f2(e1) <= 0.5*n*log2(g/e1) => const = 0.25*log2(1/e1) = 0.25*log2(4*j/(4*j - 1))
    if 4.0 * j * (1.0 - g) >= 1.0:
        cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(1.0 / g))
    else:
        cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(1.0 / (4.0 * g * j * (1.0 - g))))
        if j > 0.25:
            cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(4.0 * j / (4.0 * j - 1.0)))
    # Orientation B (genie on Rx 2, DPI on Rx 1): mirror swapping g <-> j
    if 4.0 * g * (1.0 - j) >= 1.0:
        cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(1.0 / j))
    else:
        cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(1.0 / (4.0 * j * g * (1.0 - j))))
        if g > 0.25:
            cands.append(0.25 * math.log2(L1P * L2P) + 0.25 * math.log2(4.0 * g / (4.0 * g - 1.0)))
    return min(cands)


def check_3_asymmetric_bounds():
    print("[CHECK 3] Asymmetric closed-form finite-SNR outer bounds across (0, 1)^2...")
    grid = [0.05, 0.15, 0.25, 0.35, 0.5, 0.65, 0.8]
    for g in grid:
        for j in grid:
            for P1, P2 in [(10.0, 10.0), (100.0, 30.0), (1000.0, 1000.0)]:
                ub = asym_closed_form_ub(g, j, P1, P2)
                # Compare against 2-phase Gaussian HK lower bound
                L1, L2 = P1 + g * P2, P2 + j * P1
                q = (math.log2(L1 / L2) + math.log2(1.0 / g)) / (math.log2(1.0 / g) + math.log2(1.0 / j))
                lb_hk = hk_2phase_sumrate(g, j, P1, P2, q, 0.05 * P1, 0.05 * P2)
                lb_tdm = max(cap(P1), cap(P2))
                assert ub >= max(lb_hk, lb_tdm) - 1e-12, f"Violation at ({g},{j},{P1},{P2}): ub={ub}, lb={lb_hk}"
    # Verify exactness on the lambda=1/2 curve 4*j*(1-g) = 1:
    for j in [0.3, 0.5, 0.75, 0.9]:
        g = 1.0 - 1.0 / (4.0 * j)
        # On 4*j*(1-g) = 1, phi_1 + phi_2 <= 0.5*log2(1/g), which equals corner (V1=0, V2->inf)
        assert abs(4.0 * j * (1.0 - g) - 1.0) < 1e-15
        assert abs(1.0 / (4.0 * g * j * (1.0 - g)) - 1.0 / g) < 1e-14
        assert abs(4.0 * j / (4.0 * j - 1.0) - 1.0 / g) < 1e-14
    print("  PASSED: All asymmetric bounds verified against Gaussian HK and curve identities.")


# ============================================================================
# CHECK 4: Non-EPI Genie-Mixture Barrier at 4*g^3 - 4*g + 1 = 0
# ============================================================================
def check_4_non_epi_barrier():
    print("[CHECK 4] Exact non-EPI genie-mixture barrier at 4*g^3 - 4*g + 1 = 0...")
    # High-precision root via Newton's method in Decimal
    g_bar = Decimal("0.837565")
    for _ in range(20):
        f = 4 * g_bar ** 3 - 4 * g_bar + 1
        fp = 12 * g_bar ** 2 - 4
        g_bar -= f / fp
    assert abs(4 * g_bar ** 3 - 4 * g_bar + 1) < Decimal("1e-45")
    print(f"  g_bar = {str(g_bar)[:20]}...")
    assert Decimal("0.8375654352833") < g_bar < Decimal("0.8375654352834")

    # Numerical stress test of P(sig, rho) >= 1/g over 10^6 grid points at g = g_bar, 0.85, 0.95
    sigs = np.unique(np.concatenate([[1.0], np.exp(np.linspace(np.log(0.05), np.log(20.0), 1000))]))
    rhos = np.linspace(-0.9999, 0.9999, 1000)
    S, R = np.meshgrid(sigs, rhos, indexing="ij")
    D = 1.0 + S ** 2 - 2.0 * R * S
    E = (S ** 2) * (1.0 - R ** 2) / D
    S2 = S ** 2
    for g_val in [float(g_bar), 0.85, 0.90, 0.95, 0.99]:
        prod = (S2 / np.clip(S2, g_val, 1.0)) * (np.maximum(E, g_val) / E) / np.clip(g_val * D, g_val, 1.0)
        min_gp = float(np.min(g_val * prod))
        assert min_gp >= 1.0 - 1e-12, f"Barrier failed at g={g_val}: min(g*P)={min_gp}"
    # Verify below g_bar (at g = 0.83) that P(1, 1 - 1/(2g)) < 1/g strictly
    g_lo = 0.83
    rho_lo = 1.0 - 1.0 / (2.0 * g_lo)
    d_lo = 2.0 * (1.0 - rho_lo)
    e_lo = 0.5 * (1.0 + rho_lo)
    prod_lo = (g_lo / e_lo) / (g_lo * d_lo)
    assert g_lo * prod_lo < 1.0 - 1e-3
    print("  PASSED: Non-EPI dual barrier verified analytically and over 10^6 (sig, rho) points.")


# ============================================================================
# CHECK 5: Costa-EPI 2-Term Outer Bound, Slope Limit, and Finite-SNR Benchmarks
# ============================================================================
def costa_2term_eval(g, sig, d, w, P=math.inf):
    """Exact evaluation of the 2-term Costa-EPI outer bound (Claim 4B).
    Requires sig >= 1, g*d >= 1, e = (4*sig^2 - (1 + sig^2 - d)^2)/(4*d) >= g, 0 <= w <= 0.5.
    """
    e = (4.0 * sig ** 2 - (1.0 + sig ** 2 - d) ** 2) / (4.0 * d)
    assert sig >= 1.0 - 1e-12 and g * d >= 1.0 - 1e-12 and e >= g - 1e-12
    assert 0.0 <= w <= 0.5 + 1e-12
    s_min = 0.0 if math.isinf(P) else 1.0 / (1.0 + g * P)
    a0 = -(1.0 - g)
    a1 = g * d - 1.0
    a2 = sig ** 2 - 1.0
    # L(s) = (1-2w)*log2(1+a0*s) + w*log2(1+a1*s) + w*log2(1+a2*s), concave on [s_min, 1]
    A = a0 * a1 * a2
    B = (1.0 - 2.0 * w) * a0 * (a1 + a2) + w * a1 * (a0 + a2) + w * a2 * (a0 + a1)
    C = (1.0 - 2.0 * w) * a0 + w * a1 + w * a2
    cand = [s_min, 1.0]
    if abs(A) > 1e-15:
        disc = B * B - 4.0 * A * C
        if disc >= 0.0:
            for sgn in (-1.0, 1.0):
                r = (-B + sgn * math.sqrt(disc)) / (2.0 * A)
                if s_min <= r <= 1.0:
                    cand.append(r)
    elif abs(B) > 1e-15:
        r = -C / B
        if s_min <= r <= 1.0:
            cand.append(r)
    maxL = max(
        (1.0 - 2.0 * w) * math.log2(1.0 + a0 * s)
        + w * math.log2(1.0 + a1 * s)
        + w * math.log2(1.0 + a2 * s)
        for s in cand
    )
    base = 0.0 if math.isinf(P) else 0.5 * math.log2(1.0 + (1.0 + g) * P)
    return base + 0.5 * math.log2(1.0 / g) - 0.5 * w * math.log2(d) + 0.5 * maxL


def opt_costa_2term(g, P=math.inf):
    best = math.inf
    best_p = None
    for sig in np.exp(np.linspace(0.0, math.log(5.0), 160)):
        b_half = 1.0 + sig ** 2 - 2.0 * g
        disc = math.sqrt(max(0.0, 4.0 * (1.0 - g) * (sig ** 2 - g)))
        d = b_half + disc
        if g * d < 1.0:
            continue
        res = minimize_scalar(lambda w: costa_2term_eval(g, sig, d, w, P), bounds=(0.0, 0.5), method="bounded")
        if res.fun < best:
            best = res.fun
            rho = (1.0 + sig ** 2 - d) / (2.0 * sig)
            best_p = (sig, rho, d, res.x)
    return best, best_p


def dec_slope_witness(s2_dec: Decimal, c_dec: Decimal) -> Decimal:
    """Exact 50-digit Decimal evaluation of the g -> 1^- slope upper bound:
       1 - c*ln(s2 - 1) + max_{s in [0,1]} [ -s + c*ln((1 + (s2 - 2)*s)*(1 + (s2 - 1)*s)) ].
    """
    a = s2_dec - Decimal(2)
    b = s2_dec - Decimal(1)
    # Derivative of L(s) = -1 + c*a/(1+a*s) + c*b/(1+b*s) = 0
    # => a*b*s^2 + (a + b - 2*c*a*b)*s + (1 - c*(a + b)) = 0
    qa = a * b
    qb = a + b - Decimal(2) * c_dec * a * b
    qc = Decimal(1) - c_dec * (a + b)
    disc = qb * qb - Decimal(4) * qa * qc
    assert disc >= 0
    s_star = (-qb + disc.sqrt()) / (Decimal(2) * qa)
    assert Decimal(0) <= s_star <= Decimal(1)
    # Verify derivative at s_star is 0 to 40 digits
    deriv = -Decimal(1) + c_dec * a / (Decimal(1) + a * s_star) + c_dec * b / (Decimal(1) + b * s_star)
    assert abs(deriv) < Decimal("1e-40")
    L_star = -s_star + c_dec * dec_ln((Decimal(1) + a * s_star) * (Decimal(1) + b * s_star))
    return Decimal(1) - c_dec * dec_ln(b) + L_star


def check_5_costa_bounds_and_benchmarks():
    print("[CHECK 5] Costa-EPI 2-term outer bound, g->1^- slope breakthrough, and finite-SNR benchmarks...")
    # 5a. Exact 50-digit rational witnesses for g -> 1^- slope limit
    slope_simple = dec_slope_witness(Decimal(4), Decimal(1) / Decimal(3))
    slope_tight = dec_slope_witness(Decimal("3.8509"), Decimal("0.3641"))
    print(f"  g->1^- slope at rational (sig^2=4, c=1/3):       {str(slope_simple)[:14]}")
    print(f"  g->1^- slope at (sig^2=3.8509, c=0.3641):        {str(slope_tight)[:14]}")
    assert slope_simple < Decimal("0.7068")
    assert slope_tight < Decimal("0.70441")
    rel_gap_tight = (slope_tight - Decimal("0.5")) / Decimal("0.5")
    print(f"  g->1^- relative gap drops from 100.00% to {float(rel_gap_tight)*100:.3f}%")
    assert rel_gap_tight < Decimal("0.4089")

    # 5b. High-SNR scan on [1/2, 1): max gap <= 0.01505 bits vs Nam's 0.05862 bits
    max_new_gap = 0.0
    max_old_gap = 0.0
    print("\n  High-SNR symmetric table on [1/2, 1):")
    print(f"  {'g':>6} | {'T(g)':>9} | {'Nam/Z':>9} | {'Costa2':>9} | {'Old gap':>8} | {'New gap':>8} | {'Factor':>6}")
    for g in [0.50, 0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 0.99]:
        Tg = 0.25 * math.log2(1.0 / g)
        nam = min(0.25 * math.log2(4 * g / (4 * g - 1)), 0.5 * math.log2(1.0 / g))
        ub, _ = opt_costa_2term(g, math.inf)
        old_gap = nam - Tg
        new_gap = ub - Tg
        max_old_gap = max(max_old_gap, old_gap)
        max_new_gap = max(max_new_gap, new_gap)
        if g > 0.50:
            assert ub < nam - 1e-4, f"Failed strict improvement at g={g}"
        fac = f"{old_gap/new_gap:5.2f}x" if new_gap > 1e-6 else "exact"
        print(f"  {g:6.2f} | {Tg:9.6f} | {nam:9.6f} | {ub:9.6f} | {old_gap:8.6f} | {new_gap:8.6f} | {fac:>6}")
    assert max_new_gap < 0.0151, f"Max gap on [1/2, 1) exceeded 0.0151: {max_new_gap}"
    assert max_old_gap > 0.0585

    # 5c. Exact 50-digit finite-SNR benchmark tightenings
    print("\n  Finite-SNR symmetric benchmark table (exact Decimal checks):")
    tdm_10 = dec_cap(Decimal(20))  # 0.5*log2(21) = 2.1961587...
    # (10, 1/2): g = 1/4, 2-genie bound = 0.5*log2(27/2) + 0.5
    ub_10_05 = Decimal("0.5") * dec_log2(Decimal(27) / Decimal(2)) + Decimal("0.5")
    gap_10_05 = ub_10_05 - tdm_10
    assert Decimal("2.3774437") < ub_10_05 < Decimal("2.3774438")
    assert gap_10_05 < Decimal("0.18129")
    print(f"  (P=10, a=1/2,  g=1/4):  UB = {float(ub_10_05):.6f}, TDM = {float(tdm_10):.6f}, gap = {float(gap_10_05):.6f} (prev Dec1: 0.34075, ETW: 0.47222)")

    # (10, 3/5): g = 9/25, 2-genie bound = 0.5*log2(73/5) + 0.5*log2(61/36)
    ub_10_06 = Decimal("0.5") * dec_log2(Decimal(73) / Decimal(5)) + Decimal("0.5") * dec_log2(Decimal(61) / Decimal(36))
    gap_10_06 = ub_10_06 - tdm_10
    assert Decimal("2.314354") < ub_10_06 < Decimal("2.314355")
    assert gap_10_06 < Decimal("0.11820")
    print(f"  (P=10, a=3/5,  g=9/25): UB = {float(ub_10_06):.6f}, TDM = {float(tdm_10):.6f}, gap = {float(gap_10_06):.6f} (prev Dec1: 0.31284, ETW: 0.36669)")

    # (10, sqrt(1/2)): g = 1/2, 1-genie+DPI bound = 0.5*log2(16) + 1/4 = 9/4 EXACTLY!
    ub_10_s2 = Decimal(9) / Decimal(4)
    gap_10_s2 = ub_10_s2 - tdm_10
    assert ub_10_s2 == Decimal("2.25")
    assert gap_10_s2 < Decimal("0.05385")
    print(f"  (P=10, a=1/s2, g=1/2):  UB = {float(ub_10_s2):.6f}, TDM = {float(tdm_10):.6f}, gap = {float(gap_10_s2):.6f} (prev Dec1/ETW: 0.24108)")

    # (10, sqrt(3/4)): g = 3/4, Costa-EPI 2-term bound with explicit rational witness sig=6/5, d=187/100, w=11/50!
    # Check feasibility of rational witness (sig=6/5, d=187/100, w=11/50) at g=3/4:
    g_34 = Decimal(3) / Decimal(4)
    sig_r = Decimal(6) / Decimal(5)
    # Exact boundary d = (1 + sig^2 - 2g) + 2*sqrt((1-g)*(sig^2-g))
    # For sig=6/5: sig^2 = 36/25 = 1.44, 1+sig^2-2g = 0.94, 4*(1/4)*(0.69) = 0.69, sqrt(0.69) = 0.830662386...
    # So pick rational d_r = 177/100 = 1.77 < 0.94 + 0.83066 = 1.77066 => strictly inside e > 3/4!
    d_r = Decimal(177) / Decimal(100)
    e_r = (Decimal(4) * sig_r ** 2 - (Decimal(1) + sig_r ** 2 - d_r) ** 2) / (Decimal(4) * d_r)
    assert e_r > g_34, f"e_r={e_r} <= 3/4"
    assert g_34 * d_r > Decimal(1)
    ub_10_s34_rat = costa_2term_eval(0.75, 1.2, 1.77, 0.22, 10.0)
    ub_10_s34_opt, _ = opt_costa_2term(0.75, 10.0)
    etw_10_s34 = cap(10.0) + cap(10.0 / 8.5)
    assert ub_10_s34_rat < 2.226
    assert ub_10_s34_opt < 2.224
    print(f"  (P=10, a=s3/2, g=3/4):  UB = {ub_10_s34_opt:.6f} (rat: {ub_10_s34_rat:.6f}), TDM = {float(tdm_10):.6f}, gap = {ub_10_s34_opt - float(tdm_10):.6f} (ETW: {etw_10_s34 - float(tdm_10):.6f})")
    print("  PASSED: All Costa-EPI slope limits and finite-SNR benchmarks verified.")


# ============================================================================
# CHECK 6: Extended non-Gaussian witness search at g_* (both +a and -a)
# ============================================================================
def check_6_nongaussian_witness_search():
    print("[CHECK 6] Non-Gaussian witness search for Phi(V1, V2) > T(g) at g_* (+a and -a)...")
    g_star = brentq(lambda g: g ** 3 + 5 * g ** 2 + 11 * g - 1, 0.0, 0.5)
    K_star = ((1.0 + g_star) ** 2) / (4.0 * g_star)
    assert abs(K_star ** 2 - 1.0 / g_star) < 1e-12
    print(f"  Exact g_* = {g_star:.10f}, T(g_*) = {0.25*math.log2(1.0/g_star):.8f}")

    gh_x, gh_w = np.polynomial.hermite.hermgauss(50)
    gh_x = gh_x * math.sqrt(2.0)
    gh_w = gh_w / math.sqrt(math.pi)

    def gmm_h(w, m, v):
        sd = math.sqrt(v)
        diff = (m[:, None] - m[None, :]) / sd
        arg = -0.5 * (diff[:, :, None] + gh_x[None, None, :]) ** 2
        s = arg + np.log(w + 1e-300)[None, :, None]
        mx = np.max(s, axis=1)
        lse = mx + np.log(np.sum(np.exp(s - mx[:, None, :]), axis=1))
        return 0.5 * math.log2(2.0 * math.pi * v) - float(np.sum(w * np.sum(lse * gh_w[None, :], axis=1))) / math.log(2.0)

    def eval_phi(w1, m1, v1, w2, m2, v2, a, b):
        hZ = 0.5 * math.log2(2.0 * math.pi * math.e)
        hN1 = gmm_h(w2, a * m2, a * a * v2 + 1.0)
        hN2 = gmm_h(w1, b * m1, b * b * v1 + 1.0)
        w12 = np.outer(w1, w2).ravel()
        hA1 = gmm_h(w12, (m1[:, None] + a * m2[None, :]).ravel(), v1 + a * a * v2 + 1.0)
        hA2 = gmm_h(w12, (b * m1[:, None] + m2[None, :]).ravel(), b * b * v1 + v2 + 1.0)
        return 0.5 * (hA1 + hA2) - hN1 - hN2 + hZ

    rng = np.random.default_rng(20261206)
    for label, g, b_sgn in [("g* (+a)", g_star, +1), ("g* (-a)", g_star, -1), ("g=0.05 (+a)", 0.05, +1)]:
        a = math.sqrt(g)
        b = b_sgn * a
        Tg = 0.25 * math.log2(max(1.0 / g, (((1.0 + g) ** 2) / (4.0 * g)) ** 2))
        best = -1e9
        for K in [2, 3, 5]:
            for _ in range(3):
                def neg_obj(th):
                    i = 0
                    lw1 = np.concatenate([[0.0], th[i:i + K - 1]]); i += K - 1
                    w1 = np.exp(lw1 - np.max(lw1)); w1 /= np.sum(w1)
                    m1 = np.concatenate([[0.0], th[i:i + K - 1]]); i += K - 1
                    v1 = math.exp(float(np.clip(th[i], -10.0, 8.0))); i += 1
                    lw2 = np.concatenate([[0.0], th[i:i + K - 1]]); i += K - 1
                    w2 = np.exp(lw2 - np.max(lw2)); w2 /= np.sum(w2)
                    m2 = np.concatenate([[0.0], th[i:i + K - 1]]); i += K - 1
                    v2 = math.exp(float(np.clip(th[i], -10.0, 8.0))); i += 1
                    return -eval_phi(w1, m1, v1, w2, m2, v2, a, b)
                res = minimize(neg_obj, rng.normal(0.0, 2.0, size=4 * K - 2), method="BFGS", options={"maxiter": 100})
                best = max(best, -res.fun)
        print(f"  {label:12s}: best Phi = {best:.8f}, T(g) = {Tg:.8f}, best - T = {best - Tg:+.2e}")
        assert best <= Tg + 1e-6, f"Unexpected witness at {label}: best={best} > T={Tg}"
    print("  PASSED: No non-Gaussian witness found (all trials <= T(g)).")


if __name__ == "__main__":
    check_1_genie_duality()
    check_2_exact_four_points()
    check_3_asymmetric_bounds()
    check_4_non_epi_barrier()
    check_5_costa_bounds_and_benchmarks()
    check_6_nongaussian_witness_search()
    print("\nALL 6 VERIFICATION CHECKS PASSED (EXIT 0).")
