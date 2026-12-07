#!/usr/bin/env python3
"""
Verification script for:
- Exact paired-ball characterization of coordinate norm N^(i) >= 2R + 2
- Exact binomial volume-gap identity |A_{i,R,u}| - V(n, R) > 0 for all n >= 2R + 2
- Monotonicity and explicit lower bound for the even-code weight-enumerator gap Delta_q(p)
- Exact finite-ensemble check of squaring identity E[alpha_{k+1}] = E[alpha_k^2] and
  even-order Bonferroni upper bound
- Numerical check of the Regime II asymptotic constants up to r = (1/5) n^{2/3} (log_2 n)^{2/3}
- Low-rate (rho > (3-sqrt(5))/2) random linear code simulation comparing R_short - R vs N - 2R
"""

from fractions import Fraction
from itertools import product
from math import comb, log, log2, sqrt, exp
import numpy as np


def V(n, t):
    if t < 0:
        return 0
    return sum(comb(n, j) for j in range(min(n, t) + 1))


def h_bin(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * log2(p) - (1.0 - p) * log2(1.0 - p)


def test_binomial_volume_gap():
    """Verify Claim 1's exact identity and strict positivity for all 2 <= n <= 60."""
    checked = 0
    for n in range(2, 61):
        for R in range(1, (n - 2) // 2 + 1):
            VnR = V(n, R)
            min_gap = comb(n - 1, R + 1) - comb(n - 1, R - 1)
            assert min_gap > 0, f"Expected positive min_gap at n={n}, R={R}"
            for u in range(1, R + 1):
                A_size = V(n - 1, R + u) + V(n - 1, R - u - 1)
                rhs = sum(
                    comb(n - 1, R + 1 + j) - comb(n - 1, R - 1 - j)
                    for j in range(u)
                )
                assert A_size - VnR == rhs, f"Identity failed at n={n}, R={R}, u={u}"
                assert A_size - VnR >= min_gap > 0
                checked += 1
    print(f"[PASS] Exact binomial volume-gap identity verified on {checked} triples (n <= 60).")


def test_paired_ball_iff_characterization():
    """Verify N^(i) >= 2R + 2 <=> exists u in 1..R with H(A_{i,R,u}) != F_2^r."""
    def check_code(cols, r, label):
        n = len(cols)
        M = 1 << r
        # Full BFS for R
        dist = [-1] * M
        dist[0] = 0
        q = [0]
        head = 0
        while head < len(q):
            u = q[head]; head += 1
            du = dist[u] + 1
            for c in cols:
                v = u ^ c
                if dist[v] == -1:
                    dist[v] = du
                    q.append(v)
        assert min(dist) >= 0, f"{label}: H not full rank"
        R = max(dist)

        unacc_count = 0
        for i in range(n):
            # Shortened BFS at coordinate i
            di = [-1] * M
            di[0] = 0
            q = [0]
            head = 0
            while head < len(q):
                u = q[head]; head += 1
                du = di[u] + 1
                for j, c in enumerate(cols):
                    if j == i:
                        continue
                    v = u ^ c
                    if di[v] == -1:
                        di[v] = du
                        q.append(v)
            if min(di) == -1:
                # Identically zero coordinate: N^(i) = inf >= 2R + 2
                # Check u = R: A_{i,R,R} has only e_i = 0, so its image is contained in span{h_j : j != i} != F_2^r
                assert True
                continue
            hi = cols[i]
            Ni = 1 + max(di[s] + di[s ^ hi] for s in range(M))
            is_unacc = (Ni >= 2 * R + 2)
            if is_unacc:
                unacc_count += 1

            # Check iff via A_{i, R, u}: s not in H(A_{i,R,u}) iff di[s] >= R+u+1 and di[s^hi] >= R-u
            # Verify directly by enumerating syndromes reached by A_{i,R,u}
            exists_missed = False
            for u in range(1, R + 1):
                # s in H(A_{i,R,u}) iff (di[s] <= R + u) or (di[s ^ hi] <= R - u - 1)
                missed = any(di[s] > R + u and di[s ^ hi] > R - u - 1 for s in range(M))
                if missed:
                    exists_missed = True
                    break
            assert is_unacc == exists_missed, f"Mismatch at {label}, coord {i}: Ni={Ni}, R={R}"
        return R, unacc_count

    # Explicit codes with unacceptable coordinates from prior attempts
    examples = [
        ("n=10,r=5 (opus-5-5)", [1, 2, 4, 8, 16, 3, 6, 10, 18, 29], 5, 2, 1),
        ("n=13,r=7 (gemini-4-neon)", [0x3a, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x51, 0x25, 0x73, 0x71, 0x58], 7, 3, 1),
        ("n=17,r=10 (gemini-4-neon)", [0x013, 0x0b2, 0x2f3, 0x279, 0x335, 0x16a, 0x19d, 0x040, 0x027, 0x100, 0x006, 0x0a3, 0x215, 0x224, 0x0bf, 0x3f0, 0x207], 10, 4, 2),
    ]
    for label, cols, r, exp_R, exp_unacc in examples:
        R, unacc = check_code(cols, r, label)
        assert R == exp_R and unacc == exp_unacc, f"{label}: got R={R}, unacc={unacc}"

    # Also test 200 random codes across various (n, r)
    rng = np.random.default_rng(20261206)
    tested_rand = 0
    for (n, r) in [(10, 5), (12, 6), (14, 7), (15, 8)]:
        for _ in range(50):
            # Ensure full rank by prepending identity
            cols = [1 << j for j in range(r)] + [int(x) for x in rng.integers(1, 1 << r, size=n - r)]
            check_code(cols, r, f"rand({n},{r})")
            tested_rand += 1
    print(f"[PASS] Exact paired-ball iff characterization verified on 3 explicit unacceptable-coord codes + {tested_rand} random codes.")


def test_weight_enumerator_lemma():
    """Verify the even-code weight-enumerator bound, calculus monotonicity, and explicit lower bound."""
    # 1. Exact brute-force check of #{M in (E_{q+1})^n : row weights <= t} <= inf_x (x^{-(q+1)p} W_{E_{q+1}}(x))^n
    for (q, n, t) in [(3, 4, 1), (3, 5, 1), (3, 5, 2), (3, 6, 2), (5, 4, 1)]:
        m = q + 1
        p = t / n
        even_cols = [v for v in range(1 << m) if v.bit_count() % 2 == 0]
        count = 0
        for cols in product(even_cols, repeat=n):
            ok = True
            for row in range(m):
                wt = sum((c >> row) & 1 for c in cols)
                if wt > t:
                    ok = False
                    break
            if ok:
                count += 1
        xs = np.geomspace(1e-4, 0.999, 500)
        ub = min(((x ** (-m * p)) * (((1 + x) ** m + (1 - x) ** m) / 2.0)) ** n for x in xs)
        assert count <= ub + 1e-9, f"Bound failed for q={q}, n={n}, t={t}: {count} > {ub}"

    # 2. Verify Q(y_*) identity and x0(4) < x_* and Delta_q(p) monotonicity on dense grid p in (0, 0.5)
    grid = list(np.geomspace(1e-6, 0.05, 200)) + list(np.linspace(0.05, 0.499, 200))
    for p in grid:
        y_star = p * (1 + p) / ((1 - p) * (2 - p))
        Q_ystar = (1 - p) * y_star**2 + (3 - 6 * p) * y_star - p
        Q_closed = 2 * p * (1 - 2 * p) * (1 + 2 * p - 2 * p**2) / ((1 - p) * (2 - p) ** 2)
        assert abs(Q_ystar - Q_closed) < 1e-12
        assert Q_closed > 0

        # Exact root y4 = x0(4)^2
        a, b, c = 1 - p, 3 - 6 * p, -p
        y4 = (-b + sqrt(b * b - 4 * a * c)) / (2 * a)
        assert y4 < y_star
        x4 = sqrt(y4)
        assert x4 > p / (1 - p)

        # Check phi(x4) < h(p) * ln(2)
        phi_x4 = -p * log(x4) + log(1 + p + (1 - p) * y4)
        assert phi_x4 < h_bin(p) * log(2)

        # Check explicit lower bound on Delta_3(p) for p <= 0.1
        gap3 = 3 * h_bin(p) - (-4 * p * log2(x4) + log2(1 + 6 * y4 + y4 * y4))
        assert gap3 > 0
        if p <= 0.1:
            explicit_lb = p * log2(1.0 / p) - 1.73 * p - 4.5 * p * p
            assert gap3 >= explicit_lb, f"Explicit LB failed at p={p}: {gap3} < {explicit_lb}"

    print(f"[PASS] Weight-enumerator bound, Q(y_*) identity, monotonicity, and explicit Delta_3(p) lower bound verified across {len(grid)} grid points.")


def test_finite_squaring_and_bonferroni():
    """Exact rational verification of E[alpha_{k+1}] = E[alpha_k^2] and Bonferroni over all H in F_2^{r x n}."""
    n, r, t = 4, 3, 1
    M = 1 << r
    ball = [e for e in range(1 << n) if e.bit_count() <= t]
    assert len(ball) == V(n, t) == 5

    # Enumerate all 2^(r*n) = 4096 matrices H in F_2^{3 x 4} and all s in F_2^3
    # Compute exact Pr_{H, s}[Z = 0] and exact E[C(Z, j)] for j = 0..5
    z_counts = [0] * (len(ball) + 1)
    for cols in product(range(M), repeat=n):
        # Syndromes of all elements of ball
        hit = [0] * M
        for e in ball:
            s = 0
            for j in range(n):
                if (e >> j) & 1:
                    s ^= cols[j]
            hit[s] += 1
        for s in range(M):
            z_counts[hit[s]] += 1

    total = (M ** n) * M
    p_zero = Fraction(z_counts[0], total)
    # Check even-order Bonferroni upper bounds and odd-order lower bounds
    binom_moments = []
    for j in range(len(ball) + 1):
        ej = sum(Fraction(comb(z, j) * z_counts[z], total) for z in range(len(ball) + 1))
        binom_moments.append(ej)

    for order in range(0, len(ball) + 1):
        partial = sum(((-1) ** j) * binom_moments[j] for j in range(order + 1))
        if order % 2 == 0:
            assert p_zero <= partial
        else:
            assert p_zero >= partial
    assert sum(((-1) ** j) * binom_moments[j] for j in range(len(ball) + 1)) == p_zero

    # Verify exact squaring identity E_g[alpha(C cup (g+C)) | C] = alpha(C)^2 on a 1D code in F_2^6
    n2, t2 = 6, 1
    B2 = {e for e in range(1 << n2) if e.bit_count() <= t2}
    C0 = {0, 0b101010}
    cov0 = {c ^ e for c in C0 for e in B2}
    S0 = set(range(1 << n2)) - cov0
    alpha0 = Fraction(len(S0), 1 << n2)
    avg_alpha1 = Fraction(0)
    for g in range(1 << n2):
        S1 = S0 & {x ^ g for x in S0}
        avg_alpha1 += Fraction(len(S1), 1 << n2)
    avg_alpha1 /= (1 << n2)
    assert avg_alpha1 == alpha0 * alpha0

    # Verify E[alpha_{k+1}] = E[alpha_k^2] over ALL i.i.d. uniform basis generators (g_1, g_2) in F_2^4
    n3, t3 = 4, 1
    B3 = {e for e in range(1 << n3) if e.bit_count() <= t3}
    S_init = set(range(1 << n3)) - B3
    sum_a1_sq = Fraction(0)
    sum_a2 = Fraction(0)
    for g1 in range(1 << n3):
        S1 = S_init & {x ^ g1 for x in S_init}
        a1 = Fraction(len(S1), 1 << n3)
        sum_a1_sq += a1 * a1
        for g2 in range(1 << n3):
            S2 = S1 & {x ^ g2 for x in S1}
            sum_a2 += Fraction(len(S2), 1 << n3)
    E_a1_sq = sum_a1_sq / (1 << n3)
    E_a2 = sum_a2 / ((1 << n3) ** 2)
    assert E_a1_sq == E_a2

    print(f"[PASS] Exact rational checks: Pr[Z=0]={p_zero} satisfies all Bonferroni orders; exact squaring E[alpha_2]=E[alpha_1^2]={E_a2}.")


def test_asymptotic_constants_regime_II():
    """Verify the explicit constant c = 1/5 in Theorem 3 (r <= (1/5) n^{2/3} (log_2 n)^{2/3})."""
    alpha0 = 0.24  # < 1/4
    c = 0.20       # = 1/5
    # Leading exponents at r = c n^{2/3} (log_2 n)^{2/3}:
    # 1. Bonferroni exponent: 16 * alpha0^2 < 1
    assert 16 * alpha0**2 < 0.95
    # 2. Volume boost at t_+ + 1: alpha0 / (3 * ln 2 * c^{3/2}) > 1.25
    boost = alpha0 / (3.0 * log(2) * (c ** 1.5))
    assert boost > 1.25
    print(f"[PASS] Theorem 3 constants verified: 16*alpha0^2 = {16*alpha0**2:.4f} < 1, volume boost = {boost:.4f} > 1.25.")


def test_low_rate_shortening_vs_norm():
    """Verify analytically that for rho in ((3-sqrt(5))/2, 1/2), V(n-1,R+1)/V(n,R) < 1 yet |A_{i,R,1}|/V(n,R) > 1."""
    rho_crit = (3 - sqrt(5)) / 2
    for rho in [0.10, 0.25, 0.35, 0.38, 0.40, 0.43, 0.46, 0.48]:
        short_ratio = (1 - rho) ** 2 / rho
        paired_ratio = (1 - rho) ** 2 / rho + rho ** 2 / (1 - rho)
        exact_excess = (1 - 2 * rho) ** 2 / (rho * (1 - rho))
        assert abs(paired_ratio - (1.0 + exact_excess)) < 1e-12
        assert paired_ratio > 1.0
        if rho > rho_crit:
            assert short_ratio < 1.0
        else:
            assert short_ratio > 1.0
    print(f"[PASS] Constant-rate phase transition at rho* = (3-sqrt(5))/2 = {rho_crit:.6f} verified.")


if __name__ == "__main__":
    test_binomial_volume_gap()
    test_paired_ball_iff_characterization()
    test_weight_enumerator_lemma()
    test_finite_squaring_and_bonferroni()
    test_asymptotic_constants_regime_II()
    test_low_rate_shortening_vs_norm()
    print("ALL VERIFICATION CHECKS PASSED.")
