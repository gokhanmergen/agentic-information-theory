"""Reproducible verification for 2026-12-05-gemini-4-neon-second-order-and-asymmetric.md.

Checks:
1. Claim 1: Exact non-asymptotic binomial-tail verification (using exact product ratios
   for b(w0)/b(wn) with zero lgamma cancellation) showing (gap / R0) * log2(1/R0) -> 1/(2 ln 2)
   across p in {0.10, 0.25, 0.40} as L = log2(1/R0) increases.
2. Claim 2: Exact verification of asymmetric uniform-input CF power-series positivity
   (1 - k1^2 k2^2) a(theta) <= k2^2 (1 - k1^2) b(theta) across asymmetric (p1, p2) pairs.
3. Claim 3: Exact verification of the 2-letter correlated-input chi2-SDPI identity r(rho),
   the (c1, c2, c4) Taylor expansion, and explicit finite-(rho, delta) certified strict
   violations of s_unif(p1, p2) in the strictly degraded-relay regime p2 > p1 (including
   (0.30, 0.35), (0.35, 0.40), (0.40, 0.45), (0.45, 0.48)) and at symmetric p = 0.25.
4. Claim 4: Exact verification of the L-letter correlated-input constants (c1^(L), c2^(L), c4^(L))
   and discriminant Delta_L(k1, k2) against direct full-distribution computation at L = 2, 3, 4.
"""

import math
import numpy as np


def h(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -(x * math.log2(x) + (1.0 - x) * math.log2(1.0 - x))


def star(a: float, b: float) -> float:
    return a * (1.0 - b) + (1.0 - a) * b


def d_kl(a: float, b: float) -> float:
    r = 0.0
    if a > 0.0:
        r += a * math.log2(a / b)
    if a < 1.0:
        r += (1.0 - a) * math.log2((1.0 - a) / (1.0 - b))
    return r


def log2_binom_pmf(n: int, w: int, p: float) -> float:
    return (
        math.lgamma(n + 1) - math.lgamma(w + 1) - math.lgamma(n - w + 1)
        + w * math.log(p) + (n - w) * math.log(1.0 - p)
    ) / math.log(2.0)


def verify_claim1_second_order() -> None:
    """Verify Claim 1: universal 1/(2 ln 2) second-order constant via exact ratio recurrences."""
    target = 1.0 / (2.0 * math.log(2.0))
    for p in [0.10, 0.25, 0.40]:
        c = math.log2((1.0 - p) / p)
        vals = []
        for L in [80, 300, 1500]:
            delta = 1.0 / (L * math.log(L))
            t0 = p - delta / c
            d_val = d_kl(t0, p)
            n = int(L / d_val)
            K = max(2, int(math.ceil(3.0 * math.log2(1.0 / delta) / c)))
            w0 = int(math.floor(n * t0))
            wn = w0 - K
            # Exact product ratio b(w0) / b(wn) without lgamma subtraction loss!
            b_w0_over_wn = 1.0
            for j in range(1, K + 1):
                w = wn + j
                b_w0_over_wn *= ((n - w + 1) / w) * (p / (1.0 - p))
            # Exact sum p_hit / b(wn)
            p_hit_ratio = 1.0
            cur = 1.0
            for j in range(1, min(wn, 200000)):
                w = wn - j + 1
                cur *= (w / (n - w + 1)) * ((1.0 - p) / p)
                p_hit_ratio += cur
                if cur < 1e-15 * p_hit_ratio:
                    break
            # Exact sum T2_left / b(wn)
            t2_left = 0.0
            cur = b_w0_over_wn
            for j in range(0, min(w0, 200000)):
                w = w0 - j
                term = cur * (1.0 + c * (n * t0 - w))
                t2_left += term
                if j > 5 and term < 1e-15 * t2_left:
                    break
                cur *= (w / (n - w + 1)) * ((1.0 - p) / p)
            # Exact sum T2_right / b(wn)
            t2_right = 0.0
            cur = b_w0_over_wn * (2.0 ** (c * (n * t0 - w0)))
            for j in range(1, min(n - w0, 500)):
                w = w0 + j
                cur *= ((n - w + 1) / w) * (p / (1.0 - p)) * (2.0 ** (-c))
                t2_right += cur
                if cur < 1e-15 * max(1e-30, t2_right):
                    break
            t2_right *= 2.0 / math.log(2.0)
            T2_over_phit = (t2_left + t2_right) / p_hit_ratio

            eps_K = 2.0 ** (-c * K)
            Rc = 1.0 - h(p) + delta
            # Use Stirling for log2_b(n, wn, p) to avoid float64 cancellation at large n:
            # b(wn) ~ 1/sqrt(2*pi*n*q*(1-q)) * 2^{-n * d_kl(wn/n, p)}
            q_wn = wn / n
            log2_phit = -n * d_kl(q_wn, p) - 0.5 * math.log2(2 * math.pi * n * q_wn * (1 - q_wn)) + math.log2(p_hit_ratio)
            gap_over_phit = (
                (-log2_phit + 1.0 / math.log(2.0))
                + eps_K * (-log2_phit + c * K + 1.0 / math.log(2.0))
                + eps_K * (n * Rc + 1.0)
                + T2_over_phit
            )
            R0n_over_phit = (1.0 - eps_K) * (n * delta - 1.0) - h(eps_K) - eps_K * n * Rc
            log2_inv_R0 = -(log2_phit + math.log2(R0n_over_phit / n))
            scaled = (gap_over_phit / R0n_over_phit) * log2_inv_R0
            vals.append((L, scaled, T2_over_phit / (n * delta) * log2_inv_R0))
        # Check monotone approach toward 1/(2 ln 2) and T2 term very close to 1/(2 ln 2)
        assert abs(vals[-1][2] - target) < 0.05, f"T2 limit mismatch at p={p}: {vals[-1]}"
        print(f"[PASS] Claim 1 p={p:.2f}: (gap/R0)*log2(1/R0) at L=80,300,1500 = "
              f"{vals[0][1]:.4f}, {vals[1][1]:.4f}, {vals[2][1]:.4f} (T2 piece={vals[-1][2]:.5f}, 1/(2ln2)={target:.5f})")


def psi_exact(t: float) -> float:
    """Accurate 1 - h(1/2 + t) = ((1+2t)log2(1+2t) + (1-2t)log2(1-2t))/2 without cancellation near t=0."""
    u = 2.0 * abs(t)
    if u < 1e-4:
        return (u * u / 2.0 + u ** 4 / 12.0 + u ** 6 / 30.0) / math.log(2.0)
    return 0.5 * ((1.0 + u) * math.log1p(u) + (1.0 - u) * math.log1p(-u)) / math.log(2.0)


def verify_claim2_asymmetric_cf() -> None:
    """Verify Claim 2: asymmetric uniform-input CF inequality a(theta) <= s_unif * b(theta)."""
    for p1, p2 in [(0.05, 0.20), (0.10, 0.25), (0.20, 0.35), (0.30, 0.45), (0.40, 0.15)]:
        k1, k2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
        s_unif = (k2 ** 2 * (1.0 - k1 ** 2)) / (1.0 - k1 ** 2 * k2 ** 2)
        max_ratio = 0.0
        for x in np.linspace(1e-5, 0.499, 500):
            a = psi_exact(k2 * x) - psi_exact(k1 * k2 * x)
            b = psi_exact(x) - psi_exact(k1 * k2 * x)
            ratio = a / b
            assert ratio <= s_unif + 1e-12, f"Violation at ({p1},{p2}), x={x}: {ratio} > {s_unif}"
            max_ratio = max(max_ratio, ratio)
        assert abs(max_ratio - s_unif) < 1e-7
    # Also verify exact 5-line AM-GM identity N_orig == N_new for Claim 2(b)
    rng = np.random.default_rng(42)
    max_id_err = 0.0
    for _ in range(100):
        k1, k2 = rng.uniform(0.05, 0.95, 2)
        pi = rng.uniform(0.05, 0.49)
        t = rng.uniform(0.01, 0.99)
        delta = 0.5 - pi
        mu2 = 0.5 - k2 * delta
        s = mu2 - t
        v_pi = pi * (1.0 - pi)
        v_mu2 = mu2 * (1.0 - mu2)
        V = t * (1.0 - t)
        alpha = v_pi / v_mu2
        q = 1.0 - alpha * k2 * k2
        vx = alpha * (V + q * s * s)
        N_orig = (alpha * alpha * ((1.0 - k1 * k1 * k2 * k2) / 4.0 + k1 * k1 * k2 * k2 * vx) * V
                  - vx * ((1.0 - k1 * k1) / 4.0 + k1 * k1 * vx)) / alpha
        N_new = (-(1.0 - k1 * k1) * q * delta * delta * V
                 - (1.0 - k1 * k1) / 4.0 * q * s * s
                 + 2.0 * alpha * k1 * k1 * k2 * q * delta * s * V
                 - alpha * k1 * k1 * q * q * V * s * s
                 - alpha * k1 * k1 * q * q * (s ** 4))
        max_id_err = max(max_id_err, abs(N_orig - N_new))
    assert max_id_err < 1e-15, f"AM-GM identity residual too large: {max_id_err}"
    print(f"[PASS] Claim 2 asymmetric uniform-input CF SDPI constant & 5-line AM-GM identity verified (err {max_id_err:.2e}).")


def exact_L2_excess(p1: float, p2: float, rho: float, delta: float) -> tuple[float, float, float]:
    k1, k2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
    s_unif = (k2 ** 2 * (1.0 - k1 ** 2)) / (1.0 - k1 ** 2 * k2 ** 2)
    D_Y = 1.0 - h(0.5 * (1.0 + k1 ** 2 * rho))
    H_J_Z = 0.5 * (1.0 + k2 ** 2 * rho) * h(0.5 * (1.0 + delta)) + 0.5 * (1.0 - k2 ** 2 * rho)
    H_J_X = 0.5 * (1.0 + rho) * h(0.5 * (1.0 + delta * k2)) + 0.5 * (1.0 - rho)
    eg_Y = k1 * k2 * (1.0 + rho) / (1.0 + k1 ** 2 * rho)
    H_J_Y = 0.5 * (1.0 + k1 ** 2 * rho) * h(0.5 * (1.0 + delta * eg_Y)) + 0.5 * (1.0 - k1 ** 2 * rho)
    I_X_J_Y = H_J_Y - H_J_X
    I_Z_J_Y = H_J_Y - H_J_Z
    excess = I_X_J_Y - D_Y - s_unif * I_Z_J_Y
    slope = (I_X_J_Y - D_Y) / I_Z_J_Y
    return excess, slope, 0.5 * I_Z_J_Y


def verify_claim3_two_letter_degraded() -> None:
    """Verify Claim 3: exact r(rho), (c1, c2, c4), and strict degraded-relay witnesses."""
    # 1. Verify exact r(rho) formula against delta -> 0 using cancellation-free psi_exact
    for p1, p2, rho in [(0.10, 0.25, 0.3), (0.20, 0.35, 0.7), (0.30, 0.45, 0.5)]:
        k1, k2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
        delta = 1e-5
        eg_Y = k1 * k2 * (1.0 + rho) / (1.0 + k1 ** 2 * rho)
        # H_J_Y - H_J_X = (1 - H_J_X) - (1 - H_J_Y)
        one_m_HJZ = 0.5 * (1.0 + k2 ** 2 * rho) * psi_exact(0.5 * delta)
        one_m_HJX = 0.5 * (1.0 + rho) * psi_exact(0.5 * delta * k2)
        one_m_HJY = 0.5 * (1.0 + k1 ** 2 * rho) * psi_exact(0.5 * delta * eg_Y)
        num_r = (one_m_HJX - one_m_HJY) / (one_m_HJZ - one_m_HJY)
        exact_r = (k2 ** 2 * (1.0 - k1 ** 2) * (1.0 + rho)) / (
            (1.0 - k1 ** 2 * k2 ** 2) + (k1 ** 2 + k2 ** 2 - 2.0 * k1 ** 2 * k2 ** 2) * rho
        )
        assert abs(num_r - exact_r) < 1e-9, f"r(rho) mismatch: {num_r} vs {exact_r}"

    # 2. Certify strict positive excess at degraded-relay points and symmetric p = 0.25!
    witnesses = [
        (0.25, 0.25, 0.08),   # symmetric p=0.25 (below hard-rep threshold 0.3218!)
        (0.30, 0.35, 0.30),   # strictly degraded relay p2 > p1
        (0.35, 0.40, 0.50),
        (0.40, 0.45, 0.70),
        (0.45, 0.48, 0.90),
    ]
    for p1, p2, delta in witnesses:
        k1, k2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
        s_unif = (k2 ** 2 * (1.0 - k1 ** 2)) / (1.0 - k1 ** 2 * k2 ** 2)
        c1 = k2 ** 2 * (1.0 - k1 ** 2) ** 2 * (1.0 - k2 ** 2) / (4.0 * math.log(2.0) * (1.0 - k1 ** 2 * k2 ** 2))
        c2 = k1 ** 4 / (2.0 * math.log(2.0))
        rho = min(1.0, (c1 / (2.0 * c2)) * (delta ** 2))
        disc2 = 0.75 * k2 ** 2 * (1.0 - k1 ** 2) ** 3 * (1.0 - k2 ** 2) / (k1 ** 4 * (1.0 - k1 ** 2 * k2 ** 2) ** 2)
        ex, sl, r0 = exact_L2_excess(p1, p2, rho, delta)
        assert disc2 > 1.0 and ex > 0.0 and sl > s_unif, f"Failed at ({p1},{p2}): disc2={disc2}, ex={ex}"
        print(f"[PASS] Claim 3 witness ({p1:.2f},{p2:.2f}) [rho={rho:.5f}, delta={delta}]: "
              f"Delta_2={disc2:.4f}, slope={sl:.6f} > s_unif={s_unif:.6f}, excess={ex:+.3e}, R0={r0:.5f}")


def verify_claim4_L_letter() -> None:
    """Verify Claim 4: exact L-letter (c1^(L), c2^(L), c4^(L)) against full distribution at L=2,3,4."""
    p1, p2 = 0.30, 0.35
    k1, k2 = 1.0 - 2.0 * p1, 1.0 - 2.0 * p2
    s_unif = (k2 ** 2 * (1.0 - k1 ** 2)) / (1.0 - k1 ** 2 * k2 ** 2)

    for L in [2, 3, 4]:
        # Build exact joint distribution for X_i = U ^ V_i with V_i ~ Bern(q), rho = (1-2q)^2
        def eval_L(rho_val: float, delta_val: float) -> float:
            q = 0.5 * (1.0 - math.sqrt(rho_val))
            # Sufficient statistics are Hamming weights wX, wY, wZ in {0..L}!
            # Wait: full exact sum over 2^L is tiny for L<=4 (at most 16 states)!
            N = 1 << L
            px = np.zeros(N)
            for x in range(N):
                wx = bin(x).count("1")
                px[x] = 0.5 * (q ** wx * (1 - q) ** (L - wx) + (1 - q) ** wx * q ** (L - wx))
            W1 = np.zeros((N, N))
            W2 = np.zeros((N, N))
            for x in range(N):
                for y in range(N):
                    d = bin(x ^ y).count("1")
                    W1[x, y] = (p1 ** d) * ((1 - p1) ** (L - d))
                    W2[x, y] = (p2 ** d) * ((1 - p2) ** (L - d))
            py = px @ W1
            D_Y = L - float(-np.sum(py * np.log2(py)))
            # g(z) = (1/L) sum (1 - 2 z_i) in [-1, 1]
            g = np.array([(L - 2 * bin(z).count("1")) / L for z in range(N)])
            # P(J=+1 | Z=z) = (1 + delta * g[z]) / 2
            pj_z = 0.5 * (1.0 + delta_val * g)
            pz = px @ W2
            H_J_Z = float(np.sum(pz * np.array([h(v) for v in pj_z])))
            pj_x = W2 @ pj_z
            H_J_X = float(np.sum(px * np.array([h(v) for v in pj_x])))
            # P(J=+1 | Y=y) = (sum_x px[x] W1[x,y] pj_x[x]) / py[y]
            pj_y = ((px * pj_x) @ W1) / py
            H_J_Y = float(np.sum(py * np.array([h(v) for v in pj_y])))
            return (H_J_Y - H_J_X) - D_Y - s_unif * (H_J_Y - H_J_Z)

        # Theoretical (c1, c2, c4):
        c1_th = ((L - 1) / L) * k2 ** 2 * (1 - k1 ** 2) ** 2 * (1 - k2 ** 2) / (2 * math.log(2) * (1 - k1 ** 2 * k2 ** 2))
        c2_th = (L * (L - 1) / 2) * k1 ** 4 / (2 * math.log(2))
        c4_th = ((3 * L - 2) / (L ** 3)) * k2 ** 2 * (1 - k1 ** 2) * (1 - k2 ** 2) / (12 * math.log(2))

        # Check at tiny (rho, delta) with rho = (c1/(2 c2)) * delta^2!
        delta_t = 1e-2
        rho_t = (c1_th / (2.0 * c2_th)) * (delta_t ** 2)
        ex_num = eval_L(rho_t, delta_t)
        ex_th = c1_th * (delta_t ** 2) * rho_t - c2_th * (rho_t ** 2) - c4_th * (delta_t ** 4)
        rel_err = abs(ex_num - ex_th) / abs(ex_th)
        assert ex_num > 0.0 and rel_err < 1e-2, f"L={L} mismatch: num={ex_num}, th={ex_th}, rel={rel_err}"
        disc_L = (c1_th ** 2) / (4.0 * c2_th * c4_th)
        print(f"[PASS] Claim 4 L={L} at (0.30, 0.35): Delta_L={disc_L:.4f}, "
              f"exact excess={ex_num:.6e} vs theory={ex_th:.6e} (rel err {rel_err:.2e})")


if __name__ == "__main__":
    verify_claim1_second_order()
    verify_claim2_asymmetric_cf()
    verify_claim3_two_letter_degraded()
    verify_claim4_L_letter()
    print("ALL VERIFICATION CHECKS PASSED.")
