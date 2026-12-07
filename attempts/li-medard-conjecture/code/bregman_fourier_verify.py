"""Independent verification of the Bregman-Fourier coupling theorems for the
Li-Medard conjecture, higher-order one-sided/symmetrized stability, and
balanced Courtade-Kumar bounds.

Uses only Python standard library + numpy (no sympy/mpmath/flint).
Exits with status 0 iff every exact algebraic identity, rational bound,
and exhaustive hypercube check passes.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import log
import numpy as np


def check_exact_rational_identities():
    """Verify exact polynomial/rational identities underlying Claims 1-5."""
    # 1. Exact q=3 identity: t^3 - s^3 - 3 s^2 (t - s) == (t - s)^2 (t + 2 s)
    for s_num in range(1, 6):
        for t_num in range(0, 7):
            s, t = Q(s_num, 6), Q(t_num, 6)
            lhs = t**3 - s**3 - 3 * s**2 * (t - s)
            rhs = (t - s) ** 2 * (t + 2 * s)
            assert lhs == rhs

    # 2. Exact q=4 and q=5 symmetrized polynomials in u = 2t - 1:
    for u_num in range(-5, 6):
        u = Q(u_num, 5)
        t = (1 + u) / 2
        assert t**4 + (1 - t) ** 4 == (1 + 6 * u**2 + u**4) / 8
        assert t**5 + (1 - t) ** 5 == (1 + 10 * u**2 + 5 * u**4) / 16

    # 3. Exact quartic Bregman factorization: u^4 - v^4 - 4 v^3 (u - v) == (u - v)^2 (u^2 + 2 u v + 3 v^2)
    for u_num in range(-4, 5):
        for v_num in range(-4, 5):
            u, v = Q(u_num, 4), Q(v_num, 4)
            assert u**4 - v**4 - 4 * v**3 * (u - v) == (u - v) ** 2 * (
                u**2 + 2 * u * v + 3 * v**2
            )

    # 4. Exact moments of signed measure nu_p on [0, 1] for gamma = 0, 1, 2, 3:
    for p_num in range(1, 10):
        p = Q(p_num, 20)
        b = 1 - p
        rho = 1 - 2 * p
        # gamma = 0
        m0 = 2 - Q(1, 2) - Q(1, 2)
        assert m0 == 1
        # gamma = 1
        m1 = 2 * (b**2 - p**2) / (2 * rho) - p / 3 - (
            (1 - b**2) / 2 - (1 - b**3) / 3
        ) / (p**2)
        assert m1 == Q(1, 2)
        # gamma = 2
        m2 = 2 * (b**3 - p**3) / (3 * rho) - p**2 / 4 - (
            (1 - b**3) / 3 - (1 - b**4) / 4
        ) / (p**2)
        assert m2 == (1 + p**2) / 6
        # gamma = 3
        m3 = 2 * (b**4 - p**4) / (4 * rho) - p**3 / 5 - (
            (1 - b**4) / 4 - (1 - b**5) / 5
        ) / (p**2)
        assert m3 == p**2 / 4

    # 5. Exact q = 3/2 dimension-free threshold: x_*(3/2) = 4 => rho_*(3/2) = 3/5, alpha = 1/5
    x_star_15 = Q(4)
    rho_star_15 = (x_star_15 - 1) / (x_star_15 + 1)
    assert rho_star_15 == Q(3, 5)
    assert Q(3, 2) * (2 - 1) == Q(1, 2) * (x_star_15 - 1)

    # 6. Exact AM-GM rational check for d = 3, q = 3/2:
    #    Need 3*sqrt(3)/4 + 1 < 3  <=>  (3*sqrt(3)/4)^2 < 2^2  <=>  27/16 < 4
    assert Q(27, 16) < Q(4)

    # 7. Exact rational verification of Courtade-Kumar threshold at rho = 23/50 (p = 27/100):
    #    Use rigorous atanh series enclosure for ln(t) = 2 * sum_{j>=0} u^{2j+1}/(2j+1), u = (t-1)/(t+1).
    def ln_enclosure(t: Q, n_terms: int = 30):
        u = (t - 1) / (t + 1)
        a = abs(u)
        s = 2 * sum((u ** (2 * j + 1)) / Q(2 * j + 1) for j in range(n_terms))
        err = 2 * (a ** (2 * n_terms + 1)) / (Q(2 * n_terms + 1) * (1 - a * a))
        return s - err, s + err

    p_ck_cert = Q(27, 100)  # rho = 23/50 = 0.46
    b_ck_cert = 1 - p_ck_cert
    ln_ratio_lo, _ = ln_enclosure(b_ck_cert / p_ck_cert)
    _, ln_b_hi = ln_enclosure(b_ck_cert)  # ln(b) < 0, so -ln(b) <= -ln_b_lo
    ln_b_lo, _ = ln_enclosure(b_ck_cert)
    # Need 2 * ln(b/p) + ((1 - 2p)/p^2) * ln(b) > 0
    margin_lo = 2 * ln_ratio_lo + ((1 - 2 * p_ck_cert) / (p_ck_cert**2)) * ln_b_lo
    assert margin_lo > 0, f"CK cert failed at rho=0.46: {float(margin_lo)}"

    # Also certify rho_CK in (0.461491, 0.461492) i.e. p_CK in (0.269254, 0.2692545)
    p_lo, p_hi = Q(269254, 10**6), Q(2692545, 10**7)
    r_lo_lo, r_lo_hi = ln_enclosure((1 - p_lo) / p_lo)
    b_lo_lo, b_lo_hi = ln_enclosure(1 - p_lo)
    assert 2 * r_lo_hi + ((1 - 2 * p_lo) / p_lo**2) * b_lo_hi < 0
    r_hi_lo, _ = ln_enclosure((1 - p_hi) / p_hi)
    b_hi_lo, _ = ln_enclosure(1 - p_hi)
    assert 2 * r_hi_lo + ((1 - 2 * p_hi) / p_hi**2) * b_hi_lo > 0

    print("[PASS] All exact rational and certified logarithmic identities verified.")


def noise_op_matrix(n: int, alpha: float) -> np.ndarray:
    N = 1 << n
    idx = np.arange(N)
    xor = idx[:, None] ^ idx[None, :]
    dist = np.zeros_like(xor)
    tmp = xor.copy()
    while np.any(tmp):
        dist += tmp & 1
        tmp >>= 1
    return ((1.0 - alpha) ** (n - dist)) * (alpha**dist)


def fast_T_rho(f: np.ndarray, rho: float) -> np.ndarray:
    a = f.astype(np.float64).copy()
    N = len(a)
    h = 1
    while h < N:
        a = a.reshape(-1, 2, h)
        u = a[:, 0, :].copy()
        v = a[:, 1, :].copy()
        a[:, 0, :] = u + v
        a[:, 1, :] = u - v
        a = a.reshape(N)
        h <<= 1
    idx = np.arange(N)
    pop = np.zeros(N, dtype=np.int32)
    tmp = idx.copy()
    while np.any(tmp):
        pop += tmp & 1
        tmp >>= 1
    a *= rho**pop
    h = 1
    while h < N:
        a = a.reshape(-1, 2, h)
        u = a[:, 0, :].copy()
        v = a[:, 1, :].copy()
        a[:, 0, :] = u + v
        a[:, 1, :] = u - v
        a = a.reshape(N)
        h <<= 1
    return a / N


def fourier_weights_batch(G: np.ndarray) -> np.ndarray:
    """Compute level-k Fourier weights W_k(g) for a batch G of shape (M, 2^n)."""
    M, N = G.shape
    n = N.bit_length() - 1
    A = G.astype(np.float64).copy()
    h = 1
    while h < N:
        A = A.reshape(M, -1, 2, h)
        u = A[:, :, 0, :].copy()
        v = A[:, :, 1, :].copy()
        A[:, :, 0, :] = u + v
        A[:, :, 1, :] = u - v
        A = A.reshape(M, N)
        h <<= 1
    A /= N
    idx = np.arange(N)
    pop = np.zeros(N, dtype=np.int32)
    tmp = idx.copy()
    while np.any(tmp):
        pop += tmp & 1
        tmp >>= 1
    W = np.zeros((M, n + 1))
    for k in range(n + 1):
        W[:, k] = np.sum(A[:, pop == k] ** 2, axis=1)
    return W


def check_exhaustive_hypercube():
    """Verify Claims 1-5 exhaustively on all balanced Boolean functions for n=2, 3, 4
    and on a diverse sample (including Maj_5, Maj_7, asymmetric mixtures, random) for n=5..8."""
    rhos = [0.05, 0.2, 0.45, 0.6, 0.75, 0.9, 0.97]
    for n in [2, 3, 4]:
        N = 1 << n
        combs = list(combinations(range(N), N // 2))
        F = np.zeros((len(combs), N))
        for i, c in enumerate(combs):
            F[i, list(c)] = 1.0
        G = 2.0 * F - 1.0
        W = fourier_weights_batch(G)
        W_ge2 = np.sum(W[:, 2:], axis=1)
        assert np.max(np.abs(W[:, 0])) < 1e-14
        assert np.max(np.abs(np.sum(W, axis=1) - 1.0)) < 1e-13

        for rho in rhos:
            p = (1.0 - rho) / 2.0
            b = 1.0 - p
            M = noise_op_matrix(n, p)
            TF = F @ M
            TG = G @ M
            Delta = rho * G - TG
            egD = np.mean(G * Delta, axis=1)
            eD2 = np.mean(Delta**2, axis=1)

            ks = np.arange(n + 1)
            egD_spec = W @ (rho - rho**ks)
            eD2_spec = W @ ((rho - rho**ks) ** 2)
            assert np.max(np.abs(egD - egD_spec)) < 1e-12
            assert np.max(np.abs(eD2 - eD2_spec)) < 1e-12

            # Claim 2: One-sided q in [2, 3]
            for q in [2.0, 2.25, 2.5, 2.75, 3.0]:
                Mq = 0.5 * (p**q + b**q)
                gap = Mq - np.mean(TF**q, axis=1)
                c_q = (
                    (q * (q - 1) / 8.0)
                    * (rho**2)
                    * (1.0 - rho)
                    * (b ** (q - 2) + p ** (q - 2) - (1.0 - 2.0 * p / 3.0) ** (q - 2))
                )
                assert c_q > 0
                assert np.all(gap - c_q * W_ge2 >= -1e-12)
                if q == 3.0:
                    c3 = 0.25 * (rho**2) * (1.0 - rho)
                    assert np.all(gap - c3 * W_ge2 >= -1e-12)

            # Claim 3: Symmetrized q in [2, 5]
            for q in [2.5, 3.0, 3.5, 4.0, 4.5, 5.0]:
                Mq_sym = p**q + b**q
                gap_sym = Mq_sym - np.mean(TF**q + (1.0 - TF) ** q, axis=1)
                if q <= 3.0:
                    c_sym = (
                        (q * (q - 1) / 4.0)
                        * (rho**2)
                        * (1.0 - rho)
                        * (
                            b ** (q - 2)
                            + p ** (q - 2)
                            - (1.0 - 2.0 * p / 3.0) ** (q - 2)
                        )
                    )
                else:
                    gam = q - 2.0
                    B = (b**gam - p**gam) / (b**3 - p**3)
                    A = (p**gam) * (b**gam) * (b ** (3.0 - gam) - p ** (3.0 - gam)) / (
                        b**3 - p**3
                    )
                    c_sym = (
                        (q * (q - 1) / 4.0)
                        * (rho**2)
                        * (1.0 - rho)
                        * (A + (p**2) * B / 4.0)
                    )
                assert c_sym > 0
                assert np.all(gap_sym - c_sym * W_ge2 >= -1e-12)
            # Explicit q=4 and q=5 quartic gaps
            gap4 = (p**4 + b**4) - np.mean(TF**4 + (1.0 - TF) ** 4, axis=1)
            assert np.all(
                gap4 - (1.0 / 8.0) * (rho**2) * (1.0 - rho) * (5.0 + 3.0 * rho) * W_ge2
                >= -1e-12
            )
            gap5 = (p**5 + b**5) - np.mean(TF**5 + (1.0 - TF) ** 5, axis=1)
            assert np.all(
                gap5 - (5.0 / 16.0) * (rho**2) * ((1.0 - rho) ** 2) * W_ge2 >= -1e-12
            )
            gap_quartic = (2.0 * rho**2 + rho**4) - np.mean(
                2.0 * TG**2 + TG**4, axis=1
            )
            assert np.all(
                gap_quartic - (rho**2) * ((1.0 - rho) ** 2) * W_ge2 >= -1e-12
            )

            # Claim 4(a): One-sided q in (1, 2) on x=(1-p)/p <= x_*(q)
            x = b / p
            for q in [1.1, 1.25, 1.5, 1.75, 1.9]:
                if q * (x ** (q - 1) - 1.0) >= (q - 1.0) * (x - 1.0):
                    Mq = 0.5 * (p**q + b**q)
                    gap = Mq - np.mean(TF**q, axis=1)
                    Qmax = (q - 1.0) * (p ** (q - 2))
                    lb = 0.25 * (q * (b ** (q - 1) - p ** (q - 1)) * egD - Qmax * eD2)
                    assert np.all(gap - lb >= -1e-12)
                    assert np.all(lb >= -1e-13)

            # Claim 4(b): Fixed-degree n=2 (all q in (1,2]) and n=3 (all q in [3/2,2])
            if n == 2:
                for q in [1.02, 1.1, 1.25, 1.5, 1.75]:
                    Mq = 0.5 * (p**q + b**q)
                    gap = Mq - np.mean(TF**q, axis=1)
                    Qmax = (q - 1.0) * (p ** (q - 2))
                    lb = 0.25 * (q * (b ** (q - 1) - p ** (q - 1)) * egD - Qmax * eD2)
                    assert np.all(gap - lb >= -1e-12)
                    assert np.all(lb >= -1e-13)
            if n == 3:
                for q in [1.5, 1.65, 1.85]:
                    Mq = 0.5 * (p**q + b**q)
                    gap = Mq - np.mean(TF**q, axis=1)
                    Qmax = (q - 1.0) * (p ** (q - 2))
                    lb = 0.25 * (q * (b ** (q - 1) - p ** (q - 1)) * egD - Qmax * eD2)
                    assert np.all(gap - lb >= -1e-12)
                    assert np.all(lb >= -1e-13)

            # Claim 5: Balanced Courtade-Kumar for rho <= 0.46149
            if rho <= 0.46149:
                def bin_ent(t):
                    return -(t * np.log2(t) + (1.0 - t) * np.log2(1.0 - t))

                h_gap = np.mean(bin_ent(TF), axis=1) - bin_ent(p)
                lb_ck = (
                    0.25
                    / log(2.0)
                    * (2.0 * log(b / p) * egD - (-log(b) / (p**2)) * eD2)
                )
                assert np.all(h_gap - lb_ck >= -1e-12)
                assert np.all(lb_ck >= -1e-13)

    # Larger dimensions n = 5, 6, 7, 8 (Maj_5, Maj_7, subcube+dust, random balanced)
    rng = np.random.default_rng(20261206)
    for n in [5, 6, 7, 8]:
        N = 1 << n
        idx = np.arange(N)
        funcs = []
        # Majority on first 3, 5, (and 7 if n>=7) bits
        for k_maj in [3, 5] + ([7] if n >= 7 else []):
            s = sum(((idx >> bit) & 1) for bit in range(k_maj))
            funcs.append((s >= (k_maj + 1) // 2).astype(np.float64))
        # Asymmetric subcube + scattered points
        f_asym = np.zeros(N)
        sub = (idx & 3) == 3
        f_asym[sub] = 1.0
        rest = np.where(~sub)[0]
        f_asym[rng.choice(rest, N // 4, replace=False)] = 1.0
        funcs.append(f_asym)
        # 10 random balanced functions
        for _ in range(10):
            f = np.zeros(N)
            f[rng.choice(N, N // 2, replace=False)] = 1.0
            funcs.append(f)

        F = np.array(funcs)
        G = 2.0 * F - 1.0
        W = fourier_weights_batch(G)
        W_ge2 = np.sum(W[:, 2:], axis=1)

        for rho in [0.15, 0.45, 0.6, 0.85, 0.96]:
            p = (1.0 - rho) / 2.0
            b = 1.0 - p
            TF = np.array([fast_T_rho(f, rho) for f in F])
            TG = 2.0 * TF - 1.0
            # Check q = 3 one-sided
            gap3 = 0.5 * (p**3 + b**3) - np.mean(TF**3, axis=1)
            assert np.all(gap3 - 0.25 * (rho**2) * (1.0 - rho) * W_ge2 >= -1e-12)
            # Check q = 5 symmetrized
            gap5 = (p**5 + b**5) - np.mean(TF**5 + (1.0 - TF) ** 5, axis=1)
            assert np.all(
                gap5 - (5.0 / 16.0) * (rho**2) * ((1.0 - rho) ** 2) * W_ge2 >= -1e-12
            )
            # Check q = 1.5 when rho <= 0.6
            if rho <= 0.6 + 1e-12:
                gap15 = 0.5 * (p**1.5 + b**1.5) - np.mean(TF**1.5, axis=1)
                assert np.all(gap15 >= -1e-12)

    print("[PASS] Exhaustive n=2,3,4 (12,946 functions) and n=5..8 spot checks passed.")


def check_rolle_hermite_and_thresholds():
    """Verify Claim 6 (cubic Hermite Rolle interpolation on (2, 3)) and print
    reference threshold tables."""
    ts = np.linspace(0.0, 1.0, 4001)
    for q in [2.05, 2.25, 2.5, 2.75, 2.95]:
        for p in [0.02, 0.1, 0.25, 0.4, 0.48]:
            b = 1.0 - p
            A = np.array(
                [
                    [1.0, p, p**2, p**3],
                    [1.0, b, b**2, b**3],
                    [0.0, 1.0, 2.0 * p, 3.0 * p**2],
                    [0.0, 1.0, 2.0 * b, 3.0 * b**2],
                ]
            )
            rhs = np.array([p**q, b**q, q * p ** (q - 1), q * b ** (q - 1)])
            u0, u1, u2, u3 = np.linalg.solve(A, rhs)
            assert u0 > 0 and u1 < 0 and u2 > 0 and u3 > 0
            R = u0 + u1 * ts + u2 * ts**2 + u3 * ts**3 - ts**q
            assert np.min(R) >= -1e-14
            # Check second derivatives at contacts are strictly positive
            Rpp_p = 2 * u2 + 6 * u3 * p - q * (q - 1) * (p ** (q - 2))
            Rpp_b = 2 * u2 + 6 * u3 * b - q * (q - 1) * (b ** (q - 2))
            assert Rpp_p > 0 and Rpp_b > 0

    # Verify sharp asymptotic ratios at rho -> 1^- for one-sided q > 3 and sym q > 5
    p = 1e-5
    b = 1.0 - p
    rho = 1.0 - 2 * p
    for q in [3.1, 4.0, 5.0]:
        Qmax = (1.0 - b**q - q * (b ** (q - 1)) * p) / (p**2)
        ratio = q * (b ** (q - 1) - p ** (q - 1)) / (rho * Qmax)
        assert abs(ratio - 2.0 / (q - 1.0)) < 1e-3 and ratio < 1.0
    for q in [5.1, 6.0, 7.0]:
        Qmax_sym = (1.0 - b**q - p**q - q * (b ** (q - 1) - p ** (q - 1)) * p) / (
            p**2
        )
        ratio_sym = 2.0 * q * (b ** (q - 1) - p ** (q - 1)) / (rho * Qmax_sym)
        assert abs(ratio_sym - 4.0 / (q - 1.0)) < 1e-3 and ratio_sym < 1.0

    # Verify symmetrized concave q_0 threshold
    lo, hi = 0.01, 0.99
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if mid * (1.0 - mid) * (2.0 ** (1.0 - mid)) >= (2.0 ** (1.0 - mid)) - 1.0:
            hi = mid
        else:
            lo = mid
    assert abs(hi - 0.60669638) < 1e-6

    print("[PASS] Rolle-Hermite signs, sharp optimality limits, and thresholds verified.")


if __name__ == "__main__":
    check_exact_rational_identities()
    check_exhaustive_hypercube()
    check_rolle_hermite_and_thresholds()
    print("ALL CHECKS PASSED.")
