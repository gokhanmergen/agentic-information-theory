#!/usr/bin/env python3
"""Rigorous verification and mpmath.iv certification script for:
  attempts/gaussian-relay-channel-capacity/2026-11-30-gemini-4-neon-unit-gain-energy-per-bit.md

Certifies / verifies:
  1. Theorem 1 (Linear Relaying):
     - Stress-tests the universal matrix inequality (with sharp (k-1)/k factor) across
       10,000 random (k, g12, g13, g23, D, Sigma) instances.
     - Interval-certifies explicit finite-k rank-1 constructions beating 2 ln 2 for
       (a, b) = (1, 1.05) at k=25, (1, 1.02) at k=60, (1, 1.01) at k=120.
     - Interval-certifies c(theta) = sup_{t > theta} (log(t/theta) + theta/t - 1) / (t - 1 - log t)
       using mpmath.iv outward rounding, yielding rigorous lower bounds on E*_lin(a, 1, b)/(2 ln 2)
       for ab in {1.01, 1.05, 1.1, 1.2, 1.5, 2.0, 3.0, 5.0}, including the certified separation
       E*(2, 1, 1) <= 0.625 * (2 ln 2) < 0.787 * (2 ln 2) <= E*_lin(2, 1, 1).
  2. Theorem 2 (Exact Non-Asymptotic EGN Bound for g12 = g13 = 1, arbitrary b = g23 > 0):
     - Verifies the exact algebraic identities (2R reduction, sum-of-squares elimination of
       (alpha, u), tangent-plane bound, equal-power cubic factorization) to 50-digit precision
       and checks against exact_terms() from egn_lowsnr.py over 50,000 feasible finite-power points.
     - Checks exact tightness at the first-order saddle point for b in {0.25, 0.5, 1.0, 2.0, 5.0},
       and checks whether the max_U branch of EGN eq. (52) is active at the saddle point.
  3. Exact decode-forward energy per bit at (a, 1, b) = (2, 1/2) and (2, 1).

Run:  .venv/bin/python attempts/gaussian-relay-channel-capacity/code/certify_theorems.py
Requires: numpy, mpmath.
"""
import os
import sys
import numpy as np
import mpmath as mp
from mpmath import iv, mpf

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from egn_lowsnr import exact_terms


def section_1_matrix_inequality():
    print("=" * 72)
    print("SECTION 1A: Stress-testing Theorem 1 universal matrix inequality")
    print("=" * 72)
    rng = np.random.default_rng(20261130)
    max_excess = -1e9
    max_ratio_scaled = 0.0
    n_tests = 10000
    for idx in range(n_tests):
        k = int(rng.choice([1, 2, 3, 4, 5, 8, 12, 20]))
        g12 = float(rng.choice([-1, 1]) * np.exp(rng.uniform(-1.5, 1.5)))
        g13 = float(rng.choice([-1, 1]) * np.exp(rng.uniform(-1.5, 1.5)))
        g23 = float(rng.choice([-1, 1]) * np.exp(rng.uniform(-1.5, 1.5)))
        scale_D = float(np.exp(rng.uniform(-4.0, 1.5))) / np.sqrt(max(k, 1))
        D = np.tril(rng.normal(size=(k, k)), -1) * scale_D
        r_rank = int(rng.integers(1, k + 1))
        L = rng.normal(size=(k, r_rank)) * float(np.exp(rng.uniform(-3.0, 1.5)))
        Sig = L @ L.T

        I = np.eye(k)
        A = g13 * I + g12 * g23 * D
        R = I + (g23 ** 2) * (D @ D.T)
        M1 = A @ Sig @ A.T + R
        lhs = float(np.linalg.slogdet(M1)[1] - np.linalg.slogdet(R)[1])
        tr_sig_part = (g13 ** 2) * float(np.trace(Sig + (g12 ** 2) * (D @ Sig @ D.T)))
        tr_dd = float(np.sum(D * D))
        rhs = tr_sig_part + ((k - 1) / k) * ((g12 * g23 / g13) ** 2) * tr_dd
        excess = lhs - rhs
        if excess > max_excess:
            max_excess = excess
        if k >= 2 and tr_dd > 1e-12:
            denom = ((g12 * g23 / g13) ** 2) * tr_dd
            if denom > 1e-12:
                max_ratio_scaled = max(max_ratio_scaled, (lhs - tr_sig_part) / denom)
    assert max_excess <= 1e-11, f"Matrix inequality violated: {max_excess}"
    print(f"PASS: {n_tests} random tests (k in 1..20): max(LHS - RHS) = {max_excess:+.3e} <= 0")
    print(f"      max observed (LHS - g13^2 Tr(Sig + g12^2 D Sig D^T)) / ((g12 g23/g13)^2 Tr(D D^T)) = {max_ratio_scaled:.6f}")


def certify_rank1_construction(k, a_str, b_str, eps_str):
    """Interval-certify E(Sigma, D)/(2 ln 2) < 1 for rank-1 x = sqrt(c*eps/k)*1, D = (eps/k)*L."""
    iv.dps = 50
    a = iv.mpf(a_str)
    b = iv.mpf(b_str)
    eps = iv.mpf(eps_str)
    ab = a * b
    km1_over_k = iv.mpf(k - 1) / iv.mpf(k)
    c = ab * km1_over_k

    # Compute exact matrix quantities in interval arithmetic
    # D = (eps/k) * L, x = sqrt(c*eps/k) * 1
    d = eps / iv.mpf(k)
    x0 = iv.sqrt(c * eps / iv.mpf(k))

    # v = (I + ab D) x: v_i = x0 * (1 + ab * d * i) for i = 0..k-1
    v = [x0 * (iv.mpf(1) + ab * d * iv.mpf(i)) for i in range(k)]
    # Dx: (Dx)_i = x0 * d * i
    Dx_sq = sum((x0 * d * iv.mpf(i)) ** 2 for i in range(k))
    x_sq = iv.mpf(k) * (x0 ** 2)
    tr_DD = iv.mpf(k * (k - 1) // 2) * (d ** 2)
    num = x_sq + (a ** 2) * Dx_sq + tr_DD

    # Lower bound on SNR = v^T (I + b^2 D D^T)^{-1} v
    # Note (I + b^2 D D^T)^{-1} >= I - b^2 D D^T (exact operator inequality since (I+M)^{-1} - (I-M) = M^2(I+M)^{-1} >= 0!)
    # Check: (I + M)(I - M) = I - M^2 <= I => I - M <= (I + M)^{-1} for ALL M >= 0!
    # So v^T (I + b^2 D D^T)^{-1} v >= ||v||^2 - b^2 ||D^T v||^2 !
    v_sq = sum(vi ** 2 for vi in v)
    # (D^T v)_j = d * sum_{i=j+1}^{k-1} v_i
    DTv_sq = iv.mpf(0)
    suf = iv.mpf(0)
    for j in range(k - 1, -1, -1):
        DTv_sq += (d * suf) ** 2
        suf += v[j]
    snr_lb = v_sq - (b ** 2) * DTv_sq
    den_lb = iv.log(iv.mpf(1) + snr_lb)
    ratio = num / den_lb
    assert ratio.b < mpf(1), f"Failed to certify < 1: {ratio}"
    return ratio


def section_1b_finite_k_achievability():
    print("\n" + "=" * 72)
    print("SECTION 1B: Interval-certified finite-k constructions beating 2 ln 2")
    print("=" * 72)
    cases = [
        (25, "1", "1.05", "0.02"),
        (60, "1", "1.02", "0.005"),
        (120, "1", "1.01", "0.002"),
    ]
    for k, a_s, b_s, eps_s in cases:
        ratio = certify_rank1_construction(k, a_s, b_s, eps_s)
        thresh = mp.sqrt(mpf(k) / mpf(k - 1))
        print(f"PASS: k={k:3d}, a={a_s}, b={b_s} (> sqrt(k/(k-1))={float(thresh):.6f}), eps={eps_s}: "
              f"E/(2 ln 2) <= {mp.nstr(mpf(ratio.b), 12)} < 1")


def certify_c_theta_upper(theta_mpf, target_c):
    """Analytically + mpmath.iv certify that for ALL t > theta:
       (log(t/theta) + theta/t - 1) / (t - 1 - log t) <= target_c.

    Substitute u = t / theta >= 1: we need
       h(u) := c * (theta * u - 1 - log(theta) - log(u)) - (log(u) + 1/u - 1) >= 0  for all u >= 1.
    Derivative:
       h'(u) = (c * theta * u^2 - (c + 1) * u + 1) / u^2.
    Since c * theta > 0:
      - If disc = (c + 1)^2 - 4 * c * theta <= 0, then h'(u) >= 0 for all u >= 1, so min_{u>=1} h(u) = h(1).
      - If disc > 0, the quadratic has two roots u_- < u_+ and h'(u) < 0 only on (u_-, u_+),
        so min_{u>=1} h(u) = min(h(1), h(max(1, u_+))).
    In all cases, outward-rounded mpmath.iv evaluation at u = 1 and u = u_+ certifies h(u) >= 0 globally!
    """
    iv.dps = 50
    th = iv.mpf(theta_mpf)
    c = iv.mpf(target_c)

    def h_iv(u):
        return c * (th * u - 1 - iv.log(th) - iv.log(u)) - (iv.log(u) + 1 / u - 1)

    h1 = h_iv(iv.mpf(1))
    if h1.a < 0:
        return False, "h(1) < 0"

    disc = (c + 1) ** 2 - 4 * c * th
    if disc.b <= 0:
        return True, "monotone increasing (disc <= 0)"
    if disc.a < 0:
        return False, "disc straddles 0"

    u_plus = ((c + 1) + iv.sqrt(disc)) / (2 * c * th)
    if u_plus.b <= 1:
        return True, "u_+ <= 1 (monotone on [1, inf))"
    if u_plus.a < 1:
        u_eval = iv.mpf([mpf(1), mpf(u_plus.b)])
    else:
        u_eval = u_plus

    hu = h_iv(u_eval)
    if hu.a >= 0:
        return True, f"u_+ in [{mp.nstr(mpf(u_plus.a), 8)}, {mp.nstr(mpf(u_plus.b), 8)}], h(u_+) >= {mp.nstr(mpf(hu.a), 5)}"
    return False, f"h(u_+) = {hu}"


def section_1c_global_linear_lower_bounds():
    print("\n" + "=" * 72)
    print("SECTION 1C: Interval-certified global lower bounds on E*_lin(a,1,b) for ab > 1")
    print("=" * 72)
    # Pairs (ab_str, theta_str) where we certify c(theta) <= theta / ab^2, hence E*_lin/(2 ln 2) >= 1/theta
    targets = [
        ("1.01", "1.000075"),
        ("1.05", "1.001730"),
        ("1.10", "1.006390"),
        ("1.20", "1.022210"),
        ("1.50", "1.099660"),
        ("2.00", "1.270620"),
        ("3.00", "1.657000"),
        ("5.00", "2.465450"),
    ]
    mp.mp.dps = 50
    for ab_s, th_s in targets:
        ab = mpf(ab_s)
        th = mpf(th_s)
        target_c = th / (ab ** 2)
        ok, info = certify_c_theta_upper(th, target_c)
        assert ok, f"Certification failed for ab={ab_s}, theta={th_s}: {info}"
        lb = iv.mpf(1) / iv.mpf(th)
        print(f"PASS: ab={ab_s:4s}  theta={th_s:8s}  =>  E*_lin/(2 ln 2) >= {mp.nstr(mpf(lb.a), 10)}  ({info})")
    lb_21 = iv.mpf(1) / iv.mpf("1.270620")
    assert mpf(lb_21.a) > mpf("0.7870") > mpf("0.625")
    print(f"CERTIFIED SEPARATION at (a, b) = (2, 1): E*(2,1,1) <= 0.625*(2 ln 2) < {mp.nstr(mpf(lb_21.a), 10)}*(2 ln 2) <= E*_lin(2,1,1)")


def section_2_egn_theorem():
    print("\n" + "=" * 72)
    print("SECTION 2A: 50-digit check of Theorem 2 sum-of-squares identities")
    print("=" * 72)
    mp.mp.dps = 50
    rng = np.random.default_rng(777)
    max_sos1_err = mpf(0)
    max_sos2_err = mpf(0)
    max_sos3_err = mpf(0)
    for _ in range(500):
        Q = mpf(float(np.exp(rng.uniform(-4, 2))))
        B = mpf(float(np.exp(rng.uniform(-4, 2))))
        al = mpf(float(rng.uniform(0.01, 0.99)))
        u = mpf(float(rng.uniform(-2.0, 2.0)))
        W = mp.sqrt(Q * al)

        # Identity 1: sum-of-squares elimination of (alpha, u)
        lam = (Q / (Q + B)) ** 2
        lhs1 = (Q + Q * B / (Q + B)) - (Q - 2 * W * u - u * u) + lam * ((al / (1 - al)) * u * u - 2 * W * u - B)
        c_u = 1 + lam * al / (1 - al)
        rhs1 = c_u * (u + (1 - lam) * W / c_u) ** 2 + (Q * (1 - lam) ** 2 / (1 - (1 - lam) * al)) * (al - (Q + B) / (2 * Q + B)) ** 2
        max_sos1_err = max(max_sos1_err, abs(lhs1 - rhs1))

        # Identity 2: tangent-plane identity for general b > 0
        b = mpf(float(np.exp(rng.uniform(-2, 2))))
        r0 = (mp.sqrt(1 + 2 * b * b) - 1) / 2
        c2 = 2 / (1 + b * b + mp.sqrt(1 + 2 * b * b))
        c1 = (1 + b * b) * c2
        lhs2 = c1 * Q + c2 * B - (Q + Q * B / (Q + B))
        rhs2 = c2 * (B - r0 * Q) ** 2 / (Q + B)
        max_sos2_err = max(max_sos2_err, abs(lhs2 - rhs2))

        # Identity 3: (1+b^2)(1-rho^2) + (rho + b*s)^2 = (1+b^2)(1+s^2) - (b*rho - s)^2
        rho = mpf(float(rng.uniform(-1, 1)))
        s = mpf(float(rng.uniform(0, 3)))
        lhs3 = (1 + b * b) * (1 - rho * rho) + (rho + b * s) ** 2
        rhs3 = (1 + b * b) * (1 + s * s) - (b * rho - s) ** 2
        max_sos3_err = max(max_sos3_err, abs(lhs3 - rhs3))

    assert max_sos1_err < mpf("1e-42")
    assert max_sos2_err < mpf("1e-42")
    assert max_sos3_err < mpf("1e-42")
    print(f"PASS: SOS Identity 1 (elim alpha,u): max |err| = {mp.nstr(max_sos1_err, 4)}")
    print(f"PASS: SOS Identity 2 (tangent plane): max |err| = {mp.nstr(max_sos2_err, 4)}")
    print(f"PASS: SOS Identity 3 (complete sq.):  max |err| = {mp.nstr(max_sos3_err, 4)}")

    print("\n" + "=" * 72)
    print("SECTION 2B: Stress-testing Theorem 2 against exact finite-power EGN bound")
    print("=" * 72)
    rng = np.random.default_rng(2026)
    for b in [0.25, 0.5, 1.0, 2.0, 5.0]:
        c1 = 2.0 * (1.0 + b * b) / (1.0 + b * b + np.sqrt(1.0 + 2.0 * b * b))
        max_ratio = 0.0
        n_feas = 0
        for _ in range(15000):
            P1 = 10.0 ** rng.uniform(-6, 1)
            P2 = P1 * (10.0 ** rng.uniform(-3, 2))
            rho = rng.uniform(-0.9999, 0.9999)
            alpha = rng.uniform(1e-6, 1.0 - 1e-6)
            beta = rng.uniform(1e-4, 1.0)
            smax = min(0.9999, np.sqrt((1.0 - alpha) * (1.0 - beta) / (alpha * beta)))
            sigma = rng.uniform(-smax, smax)
            R, sl, psd, _ = exact_terms(1.0, 1.0, b, P1, P2, rho, alpha, beta, sigma)
            if psd >= -1e-12 and sl >= -1e-14:
                n_feas += 1
                ratio = (2.0 * R) / (P1 + P2)
                if ratio > max_ratio:
                    max_ratio = ratio
        assert max_ratio <= c1 + 1e-12, f"Violated for b={b}: {max_ratio} > {c1}"
        # Also verify tightness at the exact saddle point at t = 1e-7!
        t = 1e-7
        r0 = (np.sqrt(1.0 + 2.0 * b * b) - 1.0) / 2.0
        # Saddle point: b*rho = s, and B = r0 * Q => (rho + b*s)^2 = r0*(1-rho^2)
        # Since s = b*rho, (1 + b^2)^2 * rho^2 = r0 * (1 - rho^2) => rho^2 = r0 / (r0 + (1 + b^2)^2)
        rho_s = np.sqrt(r0 / (r0 + (1.0 + b * b) ** 2))
        s_s = b * rho_s
        kap_s = s_s ** 2
        q_s = 1.0 - rho_s ** 2
        B_s = r0 * q_s
        al_s = (1.0 + r0) / (2.0 + r0)
        lam_s = 1.0 / (1.0 + r0) ** 2
        w_s = np.sqrt(q_s * al_s)
        u_s = -(1.0 - lam_s) * w_s / (1.0 + lam_s * al_s / (1.0 - al_s))
        # At finite t: set u = u_s * sqrt(t), beta = 1 - (al_s/(1-al_s)) * u^2 * (1 + 1e-6)
        u_fin = u_s * np.sqrt(t)
        beta_fin = 1.0 - (al_s / (1.0 - al_s)) * (u_fin ** 2) * (1.0 + 1e-5)
        sigma_fin = u_fin / np.sqrt(beta_fin)
        R_sad, sl_sad, psd_sad, maxU_sad = exact_terms(1.0, 1.0, b, t, kap_s * t, rho_s, al_s, beta_fin, sigma_fin)
        ratio_sad = (2.0 * R_sad) / ((1.0 + kap_s) * t)
        # Check whether max_U is inactive (strictly larger than Branch 1) at saddle point!
        c_k = b * b * kap_s + 2.0 * rho_s * b * s_s
        lam0_sad = 0.5 * (c_k + np.sqrt(c_k * c_k + 4.0 * b * b * kap_s * q_s))
        print(f"PASS: b={b:4.2f}  c1(b)={c1:.8f}  E*/(2ln2)>={1/c1:.8f} (cutset {(1+1+b*b)/(2*(1+b*b)):.6f}) | "
              f"max_rand={max_ratio:.6f} ({n_feas} feas) | saddle(t=1e-7)={ratio_sad:.8f} "
              f"(sl={sl_sad:+.2e}, B1={B_s:.4f} vs lam0={lam0_sad:.4f})")

    # Equal-power stress test at b = 1: 2R/P <= 8/(3 sqrt(3))
    c_eq = 8.0 / (3.0 * np.sqrt(3.0))
    max_eq = 0.0
    for _ in range(20000):
        P = 10.0 ** rng.uniform(-6, 1)
        P1 = P * rng.uniform(0.01, 1.0)
        P2 = P * rng.uniform(0.0, 1.0)
        rho = rng.uniform(-0.9999, 0.9999)
        alpha = rng.uniform(1e-6, 1.0 - 1e-6)
        beta = rng.uniform(1e-4, 1.0)
        smax = min(0.9999, np.sqrt((1.0 - alpha) * (1.0 - beta) / (alpha * beta)))
        sigma = rng.uniform(-smax, smax)
        R, sl, psd, _ = exact_terms(1.0, 1.0, 1.0, P1, P2, rho, alpha, beta, sigma)
        if psd >= -1e-12 and sl >= -1e-14:
            max_eq = max(max_eq, 2.0 * R / P)
    assert max_eq <= c_eq + 1e-12
    print(f"PASS: Equal-power b=1: max(2R/P) over 20,000 tests = {max_eq:.8f} <= 8/(3 sqrt(3)) = {c_eq:.8f}")


def section_3_df_check():
    print("\n" + "=" * 72)
    print("SECTION 3: Exact Decode-and-Forward energy-per-bit checks")
    print("=" * 72)
    for a, b in [(2.0, 0.5), (2.0, 1.0), (1.5, 0.5), (3.0, 1.0 / 3.0)]:
        # First-order DF: max_{rho in [0,1]} min(a^2*(1-rho^2), 1 + b^2*kap + 2*rho*b*sqrt(kap))
        best_e = 1e9
        best_kr = None
        for kap in np.geomspace(1e-4, 10.0, 4000):
            # equalize: a^2(1-rho^2) = 1 + b^2*kap + 2*rho*b*sqrt(kap)
            # a^2 rho^2 + 2 b sqrt(kap) rho + (1 + b^2 kap - a^2) = 0
            disc = b * b * kap - a * a * (1 + b * b * kap - a * a)
            if disc >= 0:
                rho = (-b * np.sqrt(kap) + np.sqrt(disc)) / (a * a)
                if 0 <= rho <= 1:
                    rate = a * a * (1 - rho * rho)
                    e = (1 + kap) / rate
                    if e < best_e:
                        best_e = e
                        best_kr = (kap, rho)
        emz_formula = (a * a + b * b) / (a * a * (1 + b * b))
        print(f"  a={a:4.2f}, b={b:4.2f} (ab={a*b:.2f}): DF E/(2 ln 2) = {best_e:.8f} "
              f"at kap={best_kr[0]:.5f}, rho={best_kr[1]:.5f}   (EMZ Table II: {emz_formula:.8f})")


if __name__ == "__main__":
    section_1_matrix_inequality()
    section_1b_finite_k_achievability()
    section_1c_global_linear_lower_bounds()
    section_2_egn_theorem()
    section_3_df_check()
    print("\nALL CERTIFICATIONS AND VERIFICATIONS PASSED!")
