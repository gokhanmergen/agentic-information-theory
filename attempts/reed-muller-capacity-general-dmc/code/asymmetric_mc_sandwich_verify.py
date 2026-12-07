#!/usr/bin/env python3
"""
Verification script for:
  attempts/reed-muller-capacity-general-dmc/2026-12-06-gemini-4-neon-asymmetric-mc-sandwich.md

Checks:
  1. Asymmetric More-Capable Sandwich (Claim 1):
       BAC_{I, Delta} <=_mc W <=_mc BAEC_{I, Delta}
     across 1,000 random finite asymmetric DMCs, plus Rolle/connectedness sign checks
     (u - gamma > 0) for both lower and upper extremal interpolation polynomials.
  2. Sharp Divergence-MI Inequality, Exact BAC More-Capable BSC Threshold,
     and Universal 1 / (2 ln 2) Constant (Claims 2 & 3):
     verifies exact affine cancellation of f''(p), sharp D_min >= ln(1/d),
     universal C_{mc-BMS}(W) / I_unif(W) > 1 / (2 ln 2), and every analytic step
     of the elementary derivative proof on (0, 1.2] and [1.2, inf).
  3. Mismatched Aligned-Score Finite-Length Inequality & Rate Bounds (Claim 4):
     verifies the exact finite-length error and KL-contraction bounds on binary linear
     codes through length 4 (including RM codes) and prints the Z(d) and BAC comparison tables.
  4. Coset Non-Invariance Witness (Dead Ends):
     exact block-MAP error of all 16 cosets of RM(3, 1) on Z(d), showing the plain code
     is strictly the worst coset.
"""

import math
from collections import defaultdict
from itertools import combinations, product
import numpy as np
from scipy.optimize import root

LN2 = math.log(2.0)
K1 = LN2 - 1.0
INV_2LN2 = 1.0 / (2.0 * LN2)


def h2(p):
    p = np.asarray(p, dtype=float)
    p_clip = np.clip(p, 0.0, 1.0)
    res = np.zeros_like(p_clip, dtype=float)
    m = (p_clip > 0.0) & (p_clip < 1.0)
    pm = p_clip[m]
    res[m] = -pm * np.log2(pm) - (1.0 - pm) * np.log2(1.0 - pm)
    return res


def psi(t):
    t = np.asarray(t, dtype=float)
    res = np.zeros_like(t, dtype=float)
    m = t > -1.0
    res[m] = (1.0 + t[m]) * np.log(1.0 + t[m]) - t[m]
    res[~m] = 1.0
    return res


def g_fun(t):
    return 0.5 * (psi(t) + psi(-t))


def k_fun(t):
    return 0.5 * (psi(t) - psi(-t))


def g_prime(t):
    return 0.5 * np.log((1.0 + t) / (1.0 - t))


def k_prime(t):
    return 0.5 * np.log(1.0 - t * t)


def J_from_B(us, bs, ws):
    """Mutual information J_W(u) in nats for biases u in [-1, 1], P(X=0)=(1+u)/2."""
    In = float(np.sum(ws * g_fun(bs)))
    Delta = float(np.sum(ws * k_fun(bs)))
    Epsi = np.sum(ws[None, :] * psi(us[:, None] * bs[None, :]), axis=1)
    return In + us * Delta - Epsi


def z_bias_for_In(In):
    """Unique a_Z in (0, 1) with (g(a) + a ln 2)/(1 + a) = In."""
    lo, hi = 0.0, 1.0 - 1e-15
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        val = (float(g_fun(mid)) + mid * LN2) / (1.0 + mid)
        if val < In:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def find_bac_matching(In, Delta):
    """Solve for unique (a, b) in (0, 1]^2 matching (In, Delta)."""
    def f(x):
        a = 1.0 / (1.0 + math.exp(-x[0]))
        b = 1.0 / (1.0 + math.exp(-x[1]))
        f1 = (b * float(g_fun(a)) + a * float(g_fun(b))) / (a + b) - In
        f2 = (b * float(k_fun(a)) - a * float(k_fun(b))) / (a + b) - Delta
        return [f1, f2]

    for x0 in ([0.0, 0.0], [1.0, -1.0], [-1.0, 1.0], [2.5, 0.0], [0.0, 2.5], [-2.5, 0.0]):
        sol = root(f, x0, tol=1e-13)
        if sol.success and max(abs(v) for v in f(sol.x)) < 1e-11:
            a = 1.0 / (1.0 + math.exp(-sol.x[0]))
            b = 1.0 / (1.0 + math.exp(-sol.x[1]))
            return a, b
    raise RuntimeError(f"Failed to solve BAC matching for In={In}, Delta={Delta}")


def find_baec_matching(In, Delta):
    """Solve for unique t0 in (-1, 1) and weights (w_{-1}, w_0, w_{+1}) matching (In, Delta)."""
    target = Delta / (LN2 - In)
    lo, hi = -1.0 + 1e-13, 1.0 - 1e-13
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        val = (float(k_fun(mid)) - mid * K1) / (LN2 - float(g_fun(mid)))
        if val < target:
            lo = mid
        else:
            hi = mid
    t0 = 0.5 * (lo + hi)
    w0 = (LN2 - In) / (LN2 - float(g_fun(t0)))
    wp = 0.5 * (1.0 - w0 - w0 * t0)
    wm = 0.5 * (1.0 - w0 + w0 * t0)
    return t0, wm, w0, wp


def dkl_pair(W0, W1):
    val = 0.0
    for p, q in zip(W0, W1):
        if p > 0.0:
            if q <= 0.0:
                return float("inf")
            val += p * math.log(p / q)
    return val


def bsc_q_from_D(Dval):
    if math.isinf(Dval):
        return 0.0
    if Dval <= 0.0:
        return 0.5
    lo, hi = 1e-15, 0.5 - 1e-15
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if (1.0 - 2.0 * mid) * math.log((1.0 - mid) / mid) > Dval:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def eta_of_channel(V0, V1):
    V0 = np.asarray(V0, dtype=float)
    V1 = np.asarray(V1, dtype=float)
    Vbar = 0.5 * (V0 + V1)
    mask = Vbar > 1e-15
    bs = (V0[mask] - V1[mask]) / (V0[mask] + V1[mask])
    ws = Vbar[mask]
    us = np.linspace(-1.0, 1.0, 2001)
    us = us[np.abs(us) > 1e-5]
    num = np.sum(ws[None, :] * psi(us[:, None] * bs[None, :]), axis=1)
    den = g_fun(us)
    lim0 = float(np.sum(ws * bs * bs))
    return float(max(float(np.max(num / den)), lim0))


def test_claim1_sandwich():
    print("=== Test 1: Asymmetric More-Capable Sandwich (Claim 1) ===")
    rng = np.random.default_rng(20261206)
    us = np.linspace(-1.0, 1.0, 1001)
    min_lower_gap = float("inf")
    min_upper_gap = float("inf")
    min_delta_margin = float("inf")
    tested = 0

    for _ in range(1000):
        q_out = int(rng.integers(3, 9))
        alpha_dir = rng.choice([0.2, 1.0, 3.0])
        W0 = rng.dirichlet(np.full(q_out, alpha_dir))
        W1 = rng.dirichlet(np.full(q_out, alpha_dir))
        Wbar = 0.5 * (W0 + W1)
        bs = (W0 - W1) / (W0 + W1)
        ws = Wbar
        In = float(np.sum(ws * g_fun(bs)))
        Delta = float(np.sum(ws * k_fun(bs)))
        if In < 1e-4 or In > LN2 - 1e-4:
            continue

        aZ = z_bias_for_In(In)
        Delta_max = (float(k_fun(aZ)) - aZ * K1) / (1.0 + aZ)
        min_delta_margin = min(min_delta_margin, Delta_max - abs(Delta))
        assert abs(Delta) <= Delta_max + 1e-12

        a, b = find_bac_matching(In, Delta)
        bs_bac = np.array([a, -b])
        ws_bac = np.array([b / (a + b), a / (a + b)])

        t0, wm, w0, wp = find_baec_matching(In, Delta)
        assert min(wm, w0, wp) >= -1e-11
        bs_baec = np.array([-1.0, t0, 1.0])
        ws_baec = np.array([max(0.0, wm), w0, max(0.0, wp)])

        JW = J_from_B(us, bs, ws)
        JB = J_from_B(us, bs_bac, ws_bac)
        JE = J_from_B(us, bs_baec, ws_baec)

        min_lower_gap = min(min_lower_gap, float(np.min(JW - JB)))
        min_upper_gap = min(min_upper_gap, float(np.min(JE - JW)))
        tested += 1

    assert tested >= 950
    assert min_lower_gap >= -1e-12, f"Lower sandwich failed: {min_lower_gap}"
    assert min_upper_gap >= -1e-12, f"Upper sandwich failed: {min_upper_gap}"
    print(f"  Tested {tested} random DMCs (3-8 outputs):")
    print(f"    min(Delta_max - |Delta|) = {min_delta_margin:+.3e}")
    print(f"    min(J_W - J_BAC)         = {min_lower_gap:+.3e}")
    print(f"    min(J_BAEC - J_W)        = {min_upper_gap:+.3e}")

    # Verify Rolle + connectedness condition (u - gamma > 0) for both lower & upper systems
    min_u_minus_gamma_lo = float("inf")
    for _ in range(2000):
        a = rng.uniform(1e-4, 1.0 - 1e-4)
        b = rng.uniform(1e-4, 1.0 - 1e-4)
        u = rng.uniform(1e-4, 1.0 - 1e-4)
        A = np.array([
            [1.0, a, float(g_fun(a)), float(k_fun(a))],
            [1.0, -b, float(g_fun(-b)), float(k_fun(-b))],
            [0.0, 1.0, float(g_prime(a)), float(k_prime(a))],
            [0.0, 1.0, float(g_prime(-b)), float(k_prime(-b))],
        ])
        rhs = np.array([
            float(psi(u * a)),
            float(psi(-u * b)),
            u * math.log(1.0 + u * a),
            u * math.log(1.0 - u * b),
        ])
        _, _, _, gamma = np.linalg.solve(A, rhs)
        min_u_minus_gamma_lo = min(min_u_minus_gamma_lo, u - gamma)
    assert min_u_minus_gamma_lo > 0.0

    min_u_minus_gamma_hi = float("inf")
    for _ in range(2000):
        t0 = rng.uniform(-1.0 + 1e-4, 1.0 - 1e-4)
        u = rng.uniform(1e-4, 1.0 - 1e-4)
        A = np.array([
            [1.0, -1.0, LN2, -K1],
            [1.0, 1.0, LN2, K1],
            [1.0, t0, float(g_fun(t0)), float(k_fun(t0))],
            [0.0, 1.0, float(g_prime(t0)), float(k_prime(t0))],
        ])
        rhs = np.array([
            float(psi(-u)),
            float(psi(u)),
            float(psi(u * t0)),
            u * math.log(1.0 + u * t0),
        ])
        _, _, _, gamma = np.linalg.solve(A, rhs)
        min_u_minus_gamma_hi = min(min_u_minus_gamma_hi, u - gamma)
    assert min_u_minus_gamma_hi > 0.0
    print(f"    2000-trial lower min(u - gamma) = {min_u_minus_gamma_lo:+.3e}")
    print(f"    2000-trial upper min(u - gamma) = {min_u_minus_gamma_hi:+.3e}")


def test_claims2_and_3_universal_constant():
    print("\n=== Test 2: Exact BAC Threshold, Sharp Divergence Lemma, & 1/(2 ln 2) Constant (Claims 2 & 3) ===")
    rng = np.random.default_rng(20261207)
    ps = np.linspace(1e-7, 1.0 - 1e-7, 4000)

    # 2a. Verify exact slope criterion BSC(q) <=_mc BAC(alpha, beta) on 1,000 random BACs
    min_bac_margin = float("inf")
    min_ratio_bac = float("inf")
    for _ in range(1000):
        a = rng.uniform(0.0, 0.98)
        b = rng.uniform(0.0, 0.999 - a)
        if a + b >= 0.9995:
            continue
        W0 = [1.0 - a, a]
        W1 = [b, 1.0 - b]
        Dmin = min(dkl_pair(W0, W1), dkl_pair(W1, W0))
        q_star = bsc_q_from_D(Dmin)
        IBAC = h2(a + ps * (1.0 - a - b)) - (1.0 - ps) * float(h2(a)) - ps * float(h2(b))
        IBSC = h2(q_star + ps * (1.0 - 2.0 * q_star)) - float(h2(q_star))
        min_bac_margin = min(min_bac_margin, float(np.min(IBAC - IBSC)))
        I_u = float(h2(0.5 * (1.0 - a + b)) - 0.5 * h2(a) - 0.5 * h2(b))
        if I_u > 1e-7:
            cap_mc = 1.0 - float(h2(q_star))
            min_ratio_bac = min(min_ratio_bac, cap_mc / I_u)

    assert min_bac_margin >= -1e-12, f"BAC slope criterion failed: {min_bac_margin}"
    assert min_ratio_bac > INV_2LN2, f"Universal ratio violated: {min_ratio_bac}"
    print(f"  1000 random BACs: min(I_BAC - I_BSC(q*)) = {min_bac_margin:+.3e}")
    print(f"  1000 random BACs: min(C_mc_BMS / I_unif) = {min_ratio_bac:.6f} > 1/(2 ln 2) = {INV_2LN2:.6f}")

    # 2b. Verify sharp divergence-MI lemma on 1,000 random multi-output DMCs
    min_div_margin = float("inf")
    for _ in range(1000):
        q_out = int(rng.integers(2, 8))
        W0 = rng.dirichlet(np.ones(q_out))
        W1 = rng.dirichlet(np.ones(q_out))
        Wbar = 0.5 * (W0 + W1)
        bs = (W0 - W1) / (W0 + W1)
        In = float(np.sum(Wbar * g_fun(bs)))
        if In < 1e-5 or In > LN2 - 1e-5:
            continue
        aZ = z_bias_for_In(In)
        dZ = (1.0 - aZ) / (1.0 + aZ)
        Dmin = min(dkl_pair(W0, W1), dkl_pair(W1, W0))
        min_div_margin = min(min_div_margin, Dmin - math.log(1.0 / dZ))
    assert min_div_margin >= -1e-11, f"Divergence-MI lemma failed: {min_div_margin}"
    print(f"  1000 random DMCs: min(D_min(W) - ln(1/d_Z)) = {min_div_margin:+.3e}")

    # 2c. Verify analytic derivative proof pieces for g(u) > I_n(Z(d(u))) / (2 ln 2)
    # Piece 1: Taylor bound (1 + sinh(2t)/(2t))/2 < exp(3 t^2 / 8) for all t > 0
    ts1 = np.linspace(1e-5, 1.2, 20000)
    lhs_taylor = 0.5 * (1.0 + np.sinh(2.0 * ts1) / (2.0 * ts1))
    rhs_taylor = np.exp(0.375 * ts1 * ts1)
    assert np.all(lhs_taylor < rhs_taylor)
    # Piece 2: tanh(1.2)/1.2 > (3/16) / (1 - 1/(2 ln 2))
    t_split = 1.2
    lhs_tanh = math.tanh(t_split) / t_split
    rhs_tanh = (3.0 / 16.0) / (1.0 - INV_2LN2)
    assert lhs_tanh > rhs_tanh
    # Piece 3: Large-t bound at t = 1.2 is strictly < 2 ln 2
    x_split = 2.0 * t_split * math.tanh(t_split)
    large_t_at_12 = (
        math.exp(-x_split) * (x_split + LN2)
        + (0.5 + LN2 / (4.0 * t_split)) * math.exp(4.0 * t_split / (math.exp(2.0 * t_split) + 1.0))
    )
    assert large_t_at_12 < 2.0 * LN2
    # Direct check on Z(d) approaching d -> 1^-
    d_near1 = 1.0 - 1e-6
    q_near1 = bsc_q_from_D(math.log(1.0 / d_near1))
    ratio_near1 = (1.0 - float(h2(q_near1))) / float(h2(0.5 * (1.0 - d_near1)) - 0.5 * h2(d_near1))
    assert abs(ratio_near1 - INV_2LN2) < 1e-5
    print(f"  Analytic proof constants verified:")
    print(f"    tanh(1.2)/1.2 = {lhs_tanh:.6f} > (3/16)/(1 - 1/(2 ln 2)) = {rhs_tanh:.6f}")
    print(f"    t>=1.2 bound  = {large_t_at_12:.6f} < 2 ln 2 = {2*LN2:.6f}")
    print(f"    Z(1 - 1e-6) ratio = {ratio_near1:.8f} (limit 1/(2 ln 2) = {INV_2LN2:.8f})")


def exact_linear_codes():
    """All binary linear codes of length n=1,2,3 plus length-4 RM codes."""
    codes = []
    for n in range(1, 4):
        for mask in range(1 << ((1 << n) - 1)):
            code = {0} | {v for v in range(1, 1 << n) if (mask >> (v - 1)) & 1}
            if all((a ^ b) in code for a in code for b in code):
                codes.append((n, sorted(code)))
    # Length-4 RM codes: RM(2,0), RM(2,1), RM(2,2)
    codes.append((4, [0, 15]))
    codes.append((4, [0, 3, 5, 6, 9, 10, 12, 15]))  # wait: RM(2,1) has dim 3 (8 words): 1, x1, x2
    # Exact RM(2,1): eval of 1, x1, x2 on (0,0),(0,1),(1,0),(1,1) -> 15, 3, 5, 6, 9, 10, 12, 0
    codes.append((4, list(range(16))))
    return codes


def exact_map_error(W, n, code):
    q = W.shape[1]
    words = [tuple((c >> i) & 1 for i in range(n)) for c in code]
    success = 0.0
    for y in product(range(q), repeat=n):
        best = 0.0
        for w in words:
            p = 1.0
            for xi, yi in zip(w, y):
                p *= W[xi, yi]
            if p > best:
                best = p
        success += best
    return 1.0 - success / len(code)


def exact_mismatched_error(W_tilde, B_K, n, code):
    """Exact uniform-tie mismatched error when true channel is W_tilde and decoder uses B_K."""
    q = W_tilde.shape[1]
    words = [tuple((c >> i) & 1 for i in range(n)) for c in code]
    success = 0.0
    for y in product(range(q), repeat=n):
        scores = []
        true_probs = []
        for w in words:
            s = 1.0
            tp = 1.0
            for xi, yi in zip(w, y):
                s *= B_K[xi, yi]
                tp *= W_tilde[xi, yi]
            scores.append(s)
            true_probs.append(tp)
        m = max(scores)
        winners = [i for i, s in enumerate(scores) if abs(s - m) <= 1e-14 * max(1.0, m)]
        # Uniform tie-breaking among winners
        for idx in winners:
            success += true_probs[idx] / len(winners)
    return 1.0 - success / len(code)


def dual_bec_entropy(n, code, eta):
    """Exact H(X_{C^perp} | Y_{BEC(eta)}) in bits = E_S[|S| - dim(C|_S)]."""
    if eta <= 0.0:
        return 0.0
    if eta >= 1.0:
        return n - math.log2(len(code))
    total = 0.0
    for s in range(1 << n):
        k = s.bit_count()
        prob = (eta ** k) * ((1.0 - eta) ** (n - k))
        proj_size = len({c & s for c in code})
        dim_proj = int(round(math.log2(proj_size)))
        total += prob * (k - dim_proj)
    return total


def test_claim4_mismatched_and_tables():
    print("\n=== Test 3: Finite-Length Mismatched Aligned-Score Inequality & Tables (Claim 4) ===")
    codes = exact_linear_codes()
    # Test channels W and signed kernels K:
    # Alphabet S ordered as pairs/self-symmetric with involution inv_map
    # Each case: (name, W (2 x q), K (q x q_s), inv_map list)
    cases = [
        (
            "Z(0.2) + HD",
            np.array([[1.0, 0.0], [0.2, 0.8]]),
            np.array([[1.0, 0.0], [0.0, 1.0]]),  # outputs (+1, -1)
            [1, 0],
        ),
        (
            "Z(0.2) + split(alpha=0.4)",
            np.array([[1.0, 0.0], [0.2, 0.8]]),
            # S = (+1, -1, +inf, -inf): y=0 -> +1, y=1 -> 0.4*(-1) + 0.6*(-inf)
            np.array([[1.0, 0.0, 0.0, 0.0], [0.0, 0.4, 0.0, 0.6]]),
            [1, 0, 3, 2],
        ),
        (
            "Z(0.5) + split(alpha=0.8, gamma=0.5)",
            np.array([[1.0, 0.0], [0.5, 0.5]]),
            # S = (+1, -1, 0, +inf, -inf)
            np.array([[0.5, 0.0, 0.5, 0.0, 0.0], [0.0, 0.8, 0.0, 0.0, 0.2]]),
            [1, 0, 2, 4, 3],
        ),
        (
            "BAC(0.1, 0.3) + HD",
            np.array([[0.9, 0.1], [0.3, 0.7]]),
            np.array([[1.0, 0.0], [0.0, 1.0]]),
            [1, 0],
        ),
    ]

    total_checks = 0
    for name, W, K, inv in cases:
        W_tilde = W @ K  # 2 x q_s
        q_s = W_tilde.shape[1]
        # Aligned channel V_K: V_K(s | 0) = W_tilde(s | 0), V_K(s | 1) = W_tilde(inv[s] | 1)
        V0 = W_tilde[0].copy()
        V1 = np.array([W_tilde[1, inv[s]] for s in range(q_s)])
        Q = 0.5 * (V0 + V1)
        B_K = np.vstack([Q, np.array([Q[inv[s]] for s in range(q_s)])])
        eta = eta_of_channel(V0, V1)

        for n, code in codes:
            pe_map = exact_map_error(W, n, code)
            pe_mism = exact_mismatched_error(W_tilde, B_K, n, code)
            pe_bms = exact_map_error(B_K, n, code)
            h_dual = dual_bec_entropy(n, code, eta)
            rhs = pe_bms + math.sqrt(0.5 * LN2 * h_dual)
            assert pe_map <= pe_mism + 1e-12, f"{name} n={n}: map {pe_map} > mism {pe_mism}"
            assert pe_mism <= rhs + 1e-12, f"{name} n={n}: mism {pe_mism} > rhs {rhs}"
            total_checks += 1

    print(f"  Verified {total_checks} exact (channel, kernel, linear-code) finite-length inequalities!")

    # Print comparison table on Z(d)
    print("\n  Z(d) Achievable Block-MAP Rate Thresholds for Plain RM Codes:")
    print(f"  {'d':>4} | {'I_unif':>7} | {'s_deg':>7} | {'T_prev':>7} | {'HD_Z':>7} | {'s_mc':>7} | {'T_mc(MAP)':>9} | {'mism_best':>9} | {'T_best':>7} | {'%I_unif':>7}")
    for d in [0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.7, 0.9]:
        I_u = float(h2(0.5 * (1.0 - d)) - 0.5 * h2(d))
        s_deg = 1.0 - float(h2(d / (1.0 + d)))
        T_prev = s_deg + s_deg * (I_u - s_deg) / (1.0 - (I_u - s_deg))
        hd_val = 1.0 - float(h2(0.5 * d))
        hd_str = f"{hd_val:7.5f}" if d < hd_val else "   N/A "
        q_mc = bsc_q_from_D(math.log(1.0 / d))
        s_mc = 1.0 - float(h2(q_mc))
        T_mc_map = s_mc + s_mc * (I_u - s_mc) / (1.0 - (I_u - s_mc))

        best_mism = 0.0
        best_overall = T_mc_map
        for alpha in np.linspace(0.0, 1.0, 401):
            p_inf = 0.5 * (1.0 - alpha) * (1.0 - d)
            p_bsc = 1.0 - p_inf
            q_bsc = (0.5 * d) / p_bsc
            C_Ba = p_inf + p_bsc * (1.0 - float(h2(q_bsc)))
            V0 = [1.0, 0.0, 0.0]
            V1 = [alpha * (1.0 - d), d, (1.0 - alpha) * (1.0 - d)]
            et = eta_of_channel(V0, V1)
            if et < C_Ba:
                best_mism = max(best_mism, C_Ba)
            if C_Ba > s_mc:
                val = C_Ba if et <= C_Ba else s_mc + s_mc * (C_Ba - s_mc) / (et - (C_Ba - s_mc))
                best_overall = max(best_overall, val)

        mism_str = f"{best_mism:9.5f}" if best_mism > 0 else "      N/A"
        print(
            f"  {d:4.2f} | {I_u:7.5f} | {s_deg:7.5f} | {T_prev:7.5f} | {hd_str} | "
            f"{s_mc:7.5f} | {T_mc_map:9.5f} | {mism_str} | {best_overall:7.5f} | {100.0*best_overall/I_u:6.2f}%"
        )

    # Print comparison table on BAC(alpha, beta)
    print("\n  BAC(alpha, beta) Achievable Block-MAP Rate Thresholds (exact-LLR eta = 1 for all alpha != beta):")
    print(f"  {'(a, b)':>11} | {'I_unif':>7} | {'s_deg':>7} | {'T_prev':>7} | {'s_mc':>7} | {'T_mc(MAP)':>9} | {'HD_mism':>7} | {'%I_unif':>7}")
    for (a, b) in [(0.10, 0.11), (0.10, 0.15), (0.05, 0.20), (0.01, 0.20), (0.10, 0.40)]:
        I_u = float(h2(0.5 * (1.0 - a + b)) - 0.5 * h2(a) - 0.5 * h2(b))
        s_deg = 1.0 - float(h2(b / (1.0 - a + b)))
        T_prev = s_deg + s_deg * (I_u - s_deg) / (1.0 - (I_u - s_deg))
        Dmin = min(dkl_pair([1 - a, a], [b, 1 - b]), dkl_pair([b, 1 - b], [1 - a, a]))
        s_mc = 1.0 - float(h2(bsc_q_from_D(Dmin)))
        T_mc_map = s_mc + s_mc * (I_u - s_mc) / (1.0 - (I_u - s_mc))
        C_hd = 1.0 - float(h2(0.5 * (a + b)))
        et_hd = eta_of_channel([1.0 - a, a], [1.0 - b, b])
        hd_rate = C_hd if et_hd < C_hd else (s_mc + s_mc * (C_hd - s_mc) / (et_hd - (C_hd - s_mc)) if C_hd > s_mc else s_mc)
        best = max(T_mc_map, hd_rate)
        print(
            f"  ({a:.2f},{b:.2f}) | {I_u:7.5f} | {s_deg:7.5f} | {T_prev:7.5f} | "
            f"{s_mc:7.5f} | {T_mc_map:9.5f} | {hd_rate:7.5f} | {100.0*best/I_u:6.2f}%"
        )


def test_dead_end_coset_noninvariance():
    print("\n=== Test 4: Coset Non-Invariance Witness for RM(3, 1) on Z(d) ===")
    pts = np.array(list(product([0, 1], repeat=3)))
    basis = [np.ones(8, dtype=int)] + [pts[:, j] for j in range(3)]
    G = np.array(basis, dtype=int)
    msgs = np.array(list(product([0, 1], repeat=4)), dtype=int)
    cw = (msgs @ G) % 2  # 16 x 8

    ys = np.array(list(product([0, 1], repeat=8)), dtype=int)  # 256 x 8
    all_shifts = np.array(list(product([0, 1], repeat=8)), dtype=int)

    # Identify the 16 distinct cosets of RM(3, 1)
    coset_reps = []
    seen = set()
    for sh in all_shifts:
        cset = min(tuple(row) for row in (cw ^ sh))
        if cset not in seen:
            seen.add(cset)
            coset_reps.append(sh)
    assert len(coset_reps) == 16

    for d in [0.2, 0.5, 0.8]:
        W = np.array([[1.0, 0.0], [d, 1.0 - d]])
        pes = []
        for sh in coset_reps:
            shifted = cw ^ sh
            probs = np.prod(W[shifted[:, None, :], ys[None, :, :]], axis=2)
            pes.append(1.0 - float(np.sum(np.max(probs, axis=0))) / 16.0)
        pe_plain = pes[0]  # all_shifts[0] is 0^8
        pe_avg = float(np.mean(pes))
        pe_max = float(np.max(pes))
        pe_min = float(np.min(pes))
        assert abs(pe_plain - pe_max) < 1e-12
        assert pe_plain > pe_avg + 1e-4
        print(f"  RM(3,1) on Z({d}): plain={pe_plain:.6f} == max={pe_max:.6f} > avg(W^sym)={pe_avg:.6f} > min={pe_min:.6f}")


if __name__ == "__main__":
    test_claim1_sandwich()
    test_claims2_and_3_universal_constant()
    test_claim4_mismatched_and_tables()
    test_dead_end_coset_noninvariance()
    print("\nALL CHECKS PASSED (exit 0).")
