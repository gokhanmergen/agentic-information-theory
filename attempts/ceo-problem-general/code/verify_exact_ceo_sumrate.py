#!/usr/bin/env python3
"""
Verification script for:
  Exact Operational Sum-Rate Distortion Function of the Two-Agent Binary Symmetric
  CEO Problem (all 0 < p1 <= p2 < 1/2, all D in [p1, 1/2]) and Complete Resolution
  of the Symmetric Rate-Distortion Region (p1 = p2 = p, all p in (0, 1/2)).

Verifies:
  1. Exact rational (fractions.Fraction) certificate for Phi(y, r) > 2 on (0, 1]
     for every odd integer r in {3, 5, 7, 9, 11, 13, 15, 17} (zero floating point).
  2. Exact analytic constants for the r >= 18 proof (Regions 1 and 2).
  3. Dense numerical cross-check of Phi(y, r) >= 2 and beta(t) <= 2(1 - alpha(t)).
  4. Multi-atom stress test of the Power-Sum Inequality:
       E[|S1|^q] + E[|S2|^q] >= (E[|S1 + S2|])^q   (q = 2, 4, 6, 8, 12, 20).
  5. Multi-atom stress test of the Separable Bias Inequality:
       E[g_{rho1}(S1)] + E[g_{rho2}(S2)] >= g_{rho1}(E[|S1 + (rho2/rho1) S2|]).
  6. End-to-end verification of every single identity and inequality in the
     operational converse proof chain on explicit blocklength-n (n = 2, 3, 4)
     deterministic CEO codes for symmetric (including p > 0.2113, p > 0.2525)
     and asymmetric channels.
"""

from fractions import Fraction
import math
import numpy as np


def h2(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    mask = (x > 0.0) & (x < 1.0)
    xm = x[mask]
    out[mask] = -xm * np.log2(xm) - (1.0 - xm) * np.log2(1.0 - xm)
    return out


def psi(s):
    return 1.0 - h2((1.0 + np.asarray(s, dtype=float)) / 2.0)


def g_rho(s, rho):
    return psi(s) - psi(rho * np.asarray(s, dtype=float))


def R_one_agent(p, D):
    if D >= 0.5:
        return 0.0
    r = (D - p) / (1.0 - 2.0 * p)
    return float(1.0 - h2(r))


def verify_exact_rational_certificate():
    """Certify Phi(y, r) > 2 on (0, 1] for odd r in {3, 5, 7, 9, 11, 13, 15, 17}."""
    print("1. Exact rational certificate for Phi(y, r) > 2 (odd r in {3..17})")
    splits = {
        3: [Fraction(0), Fraction(43, 100), Fraction(73, 100), Fraction(1)],
        5: [Fraction(0), Fraction(6, 10), Fraction(9, 10), Fraction(1)],
        7: [Fraction(0), Fraction(7, 10), Fraction(1)],
        9: [Fraction(0), Fraction(75, 100), Fraction(1)],
        11: [Fraction(0), Fraction(79, 100), Fraction(1)],
        13: [Fraction(0), Fraction(82, 100), Fraction(1)],
        15: [Fraction(0), Fraction(84, 100), Fraction(1)],
        17: [Fraction(0), Fraction(85, 100), Fraction(1)],
    }
    total = 0
    for r, pts in splits.items():
        assert pts[0] == 0 and pts[-1] == 1
        for k in range(len(pts) - 1):
            ya, yb = pts[k], pts[k + 1]
            assert ya < yb
            target = (2.0 / (1.0 + float(ya) ** r)) ** (1.0 / r)
            alpha = Fraction(math.ceil(target * 100000), 100000)
            beta = 1 + yb - yb * alpha
            assert alpha > 0 and beta > 0, f"Sign failure at r={r}, [{ya}, {yb}]"
            assert alpha ** r > Fraction(2, 1) / (1 + ya ** r), (
                f"alpha^r check failed at r={r}, [{ya}, {yb}]"
            )
            assert (beta ** r) * (1 + yb) > 1, (
                f"beta^r*(1+yb) check failed at r={r}, [{ya}, {yb}]"
            )
            total += 1
    print(f"   PASS: all {total} rational subintervals certified with exact Fraction arithmetic.")


def verify_analytic_r_ge_18():
    """Verify the explicit constants in the closed-form proof for all real r >= 18."""
    print("2. Analytic constants for all real r >= 18")
    # Exact rational check: (4/5)^18 < 1/30 => y0(18) = (0.6/18)^(1/18) > 4/5
    assert Fraction(4, 5) ** 18 < Fraction(1, 30)
    ln2 = math.log(2.0)
    # Region 1 (for all r >= 2): (0.6 - (ln 2)^2) * r - 0.18 > 0
    reg1_c = 0.6 - ln2 ** 2
    assert reg1_c > 0.119 and reg1_c * 2.0 - 0.18 > 0.05
    # Region 2 (for all r >= 18): c0 * ln(30) / (1 + ln(30)/18) - L(4/5)^2 > 0
    L45 = 1.25 * math.log(1.8)
    c0 = ln2 - 0.5
    ln30 = math.log(30.0)
    margin18 = c0 * ln30 / (1.0 + ln30 / 18.0) - L45 ** 2
    assert L45 ** 2 < 0.540
    assert margin18 > 0.012
    print(
        f"   PASS: (4/5)^18 = {float(Fraction(4,5)**18):.6f} < 1/30; "
        f"Reg1 coeff = {reg1_c:.6f}; Reg2 margin at r=18 = +{margin18:.6f}."
    )


def verify_scalar_grid():
    """Dense numerical check of Phi(y, r) >= 2 and beta(t) <= 2(1 - alpha(t))."""
    print("3. Dense grid check of Phi(y, r) >= 2 and beta(t) <= 2(1 - alpha(t))")
    y = np.linspace(1e-8, 1.0, 4000)
    t = np.linspace(0.0, 1.0 - 1e-10, 4000)
    min_phi_gap = 1e9
    min_ab_gap = 1e9
    for r in [1.0, 1.5, 2.0, 3.0, 5.0, 7.0, 11.0, 17.0, 18.0, 50.0, 200.0]:
        phi = ((1.0 + (1.0 - (1.0 + y) ** (-1.0 / r)) / y) ** r) * (1.0 + y ** r)
        min_phi_gap = min(min_phi_gap, float(np.min(phi - 2.0)))
        th = 1.0 / r
        alpha = ((1.0 + t) / 2.0) ** (1.0 + th)
        M = (((1.0 + t) ** r + (1.0 - t) ** r) / 2.0) ** th
        beta = (1.0 - t ** 2) / M
        min_ab_gap = min(min_ab_gap, float(np.min(2.0 * (1.0 - alpha) - beta)))
    assert min_phi_gap >= -1e-12
    assert min_ab_gap >= -1e-12
    print(f"   PASS: min(Phi - 2) = {min_phi_gap:+.3e}, min(2(1-alpha) - beta) = {min_ab_gap:+.3e}.")


def sample_mean_zero(rng, k):
    """Sample a random k-atom mean-zero distribution on [-1, 1]."""
    if k == 2:
        a = rng.uniform(0.0, 1.0)
        b = rng.uniform(0.0, 1.0)
        if a + b < 1e-12:
            return np.array([0.0]), np.array([1.0])
        return np.array([-a, b]), np.array([b / (a + b), a / (a + b)])
    m = max(2, k // 2)
    weights = rng.dirichlet(np.ones(m))
    xs, ps = [], []
    for w in weights:
        if rng.random() < 0.3:
            a, b = 10.0 ** rng.uniform(-4, 0, size=2)
        else:
            a, b = rng.uniform(0.0, 1.0, size=2)
        if a + b < 1e-12:
            xs.append(0.0)
            ps.append(w)
        else:
            xs.extend([-a, b])
            ps.extend([w * b / (a + b), w * a / (a + b)])
    xs = np.array(xs)
    ps = np.array(ps)
    ps /= ps.sum()
    return xs, ps


def verify_power_sum_and_separable_bias():
    """Stress-test Power-Sum Inequality and Separable Bias Inequality on multi-atom laws."""
    print("4. Multi-atom stress test of Power-Sum & Separable Bias Inequalities")
    rng = np.random.default_rng(20261206)
    qs = [2, 4, 6, 8, 12, 20]
    min_power_slack = {q: 1e9 for q in qs}
    for trial in range(5000):
        k1 = [2, 3, 6, 10][trial % 4]
        k2 = [2, 3, 6, 10][(trial // 4) % 4]
        s1, p1 = sample_mean_zero(rng, k1)
        s2, p2 = sample_mean_zero(rng, k2)
        assert abs(np.dot(p1, s1)) < 1e-12 and abs(np.dot(p2, s2)) < 1e-12
        adv = float(np.sum(np.outer(p1, p2) * np.abs(s1[:, None] + s2[None, :])))
        assert adv <= 1.0 + 1e-12
        for q in qs:
            lhs = float(np.dot(p1, np.abs(s1) ** q) + np.dot(p2, np.abs(s2) ** q))
            slack = lhs - adv ** q
            if slack < min_power_slack[q]:
                min_power_slack[q] = slack
            assert slack >= -1e-12, f"Power-sum violation at q={q}: {slack}"
    print(
        "   PASS (Power-Sum, 5000 multi-atom pairs): min slacks = "
        + ", ".join(f"q={q}:{min_power_slack[q]:+.2e}" for q in qs)
    )

    rho_pairs = [(0.9, 0.9), (0.6, 0.6), (0.4, 0.4), (0.2, 0.2), (0.8, 0.5), (0.6, 0.2), (0.95, 0.1)]
    min_sep_slack = 1e9
    for rho1, rho2 in rho_pairs:
        for trial in range(500):
            k1 = [2, 4, 8][trial % 3]
            k2 = [2, 4, 8][(trial // 3) % 3]
            s1, p1 = sample_mean_zero(rng, k1)
            s2, p2 = sample_mean_zero(rng, k2)
            lhs = float(np.dot(p1, g_rho(s1, rho1)) + np.dot(p2, g_rho(s2, rho2)))
            adv = float(np.sum(np.outer(p1, p2) * np.abs(s1[:, None] + (rho2 / rho1) * s2[None, :])))
            rhs = float(g_rho(min(adv, 1.0), rho1))
            slack = lhs - rhs
            if slack < min_sep_slack:
                min_sep_slack = slack
            assert slack >= -1e-12, f"Separable bias violation at ({rho1},{rho2}): {slack}"
    print(f"   PASS (Separable Bias, 3500 pairs across 7 (rho1,rho2)): min slack = {min_sep_slack:+.2e}.")


def entropy_dist(probs):
    p = np.asarray(probs, dtype=float)
    p = p[p > 0.0]
    return float(-np.sum(p * np.log2(p)))


def verify_operational_proof_chain():
    """Verify every identity and inequality in the operational proof on explicit blocklength-n codes."""
    print("5. End-to-end operational proof chain check on blocklength n = 2, 3, 4 deterministic codes")
    rng = np.random.default_rng(999)
    configs = [
        (2, 0.10, 0.10),
        (2, 0.25, 0.25),
        (2, 0.35, 0.35),
        (2, 0.10, 0.25),
        (3, 0.25, 0.25),
        (3, 0.35, 0.35),
        (3, 0.42, 0.42),
        (3, 0.15, 0.30),
        (4, 0.30, 0.30),
        (4, 0.20, 0.35),
    ]
    total_codes = 0
    min_final_slack = 1e9

    for n, p1, p2 in configs:
        N = 1 << n
        rho1, rho2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
        idx = np.arange(N)
        xor = idx[:, None] ^ idx[None, :]
        dist = np.zeros((N, N), dtype=int)
        for b in range(n):
            dist += (xor >> b) & 1
        W1 = (p1 ** dist) * ((1.0 - p1) ** (n - dist))
        W2 = (p2 ** dist) * ((1.0 - p2) ** (n - dist))
        bits = np.array([[(x >> i) & 1 for x in range(N)] for i in range(n)], dtype=int)

        encoder_pairs = []
        for K1, K2 in [(2, 2), (3, 3), (4, 2), (min(N, 5), min(N, 5))]:
            for _ in range(3):
                e1 = rng.integers(0, K1, size=N)
                e2 = rng.integers(0, K2, size=N)
                encoder_pairs.append((e1, K1, e2, K2))
        wts = np.array([bin(y).count("1") for y in range(N)])
        encoder_pairs.append((wts, n + 1, wts, n + 1))
        encoder_pairs.append((wts % 2, 2, (wts >= (n + 1) // 2).astype(int), 2))
        encoder_pairs.append(((idx & 1), 2, (wts >= (n + 1) // 2).astype(int), 2))

        for enc1, K1, enc2, K2 in encoder_pairs:
            PM1_X = np.zeros((N, K1))
            PM2_X = np.zeros((N, K2))
            for y in range(N):
                PM1_X[:, enc1[y]] += W1[:, y]
                PM2_X[:, enc2[y]] += W2[:, y]

            P_XM = (PM1_X[:, :, None] * PM2_X[:, None, :]) / N
            P_M = P_XM.sum(axis=0)
            H_M = entropy_dist(P_M.ravel())
            I_Y_M = H_M

            H_X_given_M = 0.0
            for m1 in range(K1):
                for m2 in range(K2):
                    pm = P_M[m1, m2]
                    if pm > 1e-15:
                        H_X_given_M += pm * entropy_dist(P_XM[:, m1, m2] / pm)
            I_X_M = n - H_X_given_M

            H_M1_X = sum(entropy_dist(PM1_X[x]) for x in range(N)) / N
            H_M2_X = sum(entropy_dist(PM2_X[x]) for x in range(N)) / N
            assert abs(I_Y_M - (I_X_M + H_M1_X + H_M2_X)) < 1e-11

            dec_bits = np.zeros((n, K1, K2), dtype=int)
            d_avg = 0.0
            for i in range(n):
                p_x1 = np.einsum("x,xab->ab", bits[i], P_XM)
                p_x0 = P_M - p_x1
                dec_bits[i] = (p_x1 >= p_x0).astype(int)
                d_avg += float(np.sum(np.minimum(p_x0, p_x1)))
            d_avg /= n
            assert d_avg >= p1 - 1e-12
            assert I_X_M / n >= 1.0 - float(h2(d_avg)) - 1e-11

            sl_sum_I = 0.0
            sl_sum_G = 0.0
            for i in range(n):
                bit_mask = 1 << i
                for x0 in range(N):
                    if x0 & bit_mask:
                        continue
                    x1 = x0 | bit_mask
                    Q1 = np.zeros((2, K1))
                    Q2 = np.zeros((2, K2))
                    for y_vec in range(N):
                        yi = (y_vec >> i) & 1
                        w1_other = W1[x0, y_vec] / (p1 if yi == 1 else (1.0 - p1))
                        w2_other = W2[x0, y_vec] / (p2 if yi == 1 else (1.0 - p2))
                        Q1[yi, enc1[y_vec]] += w1_other
                        Q2[yi, enc2[y_vec]] += w2_other
                    P1_m = 0.5 * (Q1[0] + Q1[1])
                    P2_m = 0.5 * (Q2[0] + Q2[1])
                    s1 = np.where(P1_m > 1e-15, (Q1[1] - Q1[0]) / np.maximum(Q1[0] + Q1[1], 1e-15), 0.0)
                    s2 = np.where(P2_m > 1e-15, (Q2[1] - Q2[0]) / np.maximum(Q2[0] + Q2[1], 1e-15), 0.0)
                    assert abs(np.dot(P1_m, s1)) < 1e-12 and abs(np.dot(P2_m, s2)) < 1e-12

                    I1_sl = float(np.dot(P1_m, g_rho(s1, rho1)))
                    I2_sl = float(np.dot(P2_m, g_rho(s2, rho2)))
                    pm1_x0 = (1.0 - p1) * Q1[0] + p1 * Q1[1]
                    pm1_x1 = p1 * Q1[0] + (1.0 - p1) * Q1[1]
                    I1_direct = 0.5 * (entropy_dist(pm1_x0) + entropy_dist(pm1_x1)) - 0.5 * (
                        entropy_dist(Q1[0]) + entropy_dist(Q1[1])
                    )
                    assert abs(I1_sl - I1_direct) < 1e-11

                    p0_cond = 0.5 * np.outer(PM1_X[x0], PM2_X[x0])
                    p1_cond = 0.5 * np.outer(PM1_X[x1], PM2_X[x1])
                    d_cond = float(np.sum(np.where(dec_bits[i] == 0, p1_cond, p0_cond)))
                    adv_map = float(np.sum(np.outer(P1_m, P2_m) * np.abs(rho1 * s1[:, None] + rho2 * s2[None, :])))
                    assert 1.0 - 2.0 * d_cond <= adv_map + 1e-11

                    g_cond = float(g_rho(max(0.0, 1.0 - 2.0 * d_cond) / rho1, rho1))
                    assert I1_sl + I2_sl >= g_cond - 1e-11

                    sl_sum_I += (I1_sl + I2_sl) / (n * (N // 2))
                    sl_sum_G += g_cond / (n * (N // 2))

            assert (H_M1_X + H_M2_X) / n >= sl_sum_I - 1e-11
            G_avg = float(g_rho(max(0.0, 1.0 - 2.0 * d_avg) / rho1, rho1))
            assert sl_sum_G >= G_avg - 1e-11

            R_lb = R_one_agent(p1, d_avg)
            final_slack = I_Y_M / n - R_lb
            assert final_slack >= -1e-11, f"Final bound violated: {final_slack}"
            if final_slack < min_final_slack:
                min_final_slack = final_slack
            total_codes += 1

    print(
        f"   PASS: all {total_codes} finite-blocklength deterministic CEO codes passed every "
        f"identity and inequality (min final slack = {min_final_slack:+.3e})."
    )


if __name__ == "__main__":
    verify_exact_rational_certificate()
    verify_analytic_r_ge_18()
    verify_scalar_grid()
    verify_power_sum_and_separable_bias()
    verify_operational_proof_chain()
    print("\nALL VERIFICATIONS PASSED (exit status 0).")
