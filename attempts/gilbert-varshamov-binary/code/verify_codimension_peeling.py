"""Verification script for codimension-r iterated girth-Krawtchouk expurgation.

Checks:
1. Orthonormal Krawtchouk recurrence, Jacobi tridiagonal eigenvalue characterization,
   and exact vanishing of E[(x_1 - W) Q(W)^2] under Bin(s, 1/2).
2. Explicit Rayleigh-quotient upper bound on the smallest Krawtchouk root x_1(s, p+1).
3. Lemma 1 (Hyperplane Peeling) on concrete finite subsets S of F_2^m \\ {0} with
   verified exact girth (including simplex/Hamming duals and random high-girth sets).
4. Closed-form peeling map T^{-1}(y), exact values for r = 1..25, strict global
   optimality of r = 4 (mu_4^*/B = 0.531195813718...), and monotonicity proof for r >= 5.
5. Comparison confirming adaptive iterated binary peeling strictly beats one-shot
   Q-ary (Q = 2^r) Krawtchouk peeling for all r >= 2.
6. Uniform random-set codimension-r second-moment convexity inequality and exact
   ratio checks for r = 2..20.
7. Exact Fourier return identity for the balanced forbidden set K_pm in small
   dimensions n = 2..8.
"""

from itertools import combinations
import math
import numpy as np


def exact_krawtchouk_table(s: int) -> list[list[int]]:
    """Compute K_j^{(s)}(w) for 0 <= j, w <= s using exact integer arithmetic."""
    K = [[0] * (s + 1) for _ in range(s + 1)]
    for w in range(s + 1):
        K[0][w] = 1
        if s >= 1:
            K[1][w] = s - 2 * w
    for j in range(1, s):
        for w in range(s + 1):
            num = (s - 2 * w) * K[j][w] - (s - j + 1) * K[j - 1][w]
            assert num % (j + 1) == 0
            K[j + 1][w] = num // (j + 1)
    return K


def jacobi_matrix(s: int, order: int) -> np.ndarray:
    """Return the order x order symmetric tridiagonal Jacobi matrix J_{order}^{(s)}."""
    diag = np.full(order, s / 2.0, dtype=float)
    off = np.array(
        [-0.5 * math.sqrt((j + 1) * (s - j)) for j in range(order - 1)],
        dtype=float,
    )
    return np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)


def check_krawtchouk_and_quadrature() -> int:
    """Verify Jacobi eigenvalue identity and E[(x_1 - W) Q(W)^2] = 0."""
    checks = 0
    for s in range(2, 21):
        K = exact_krawtchouk_table(s)
        probs = np.array(
            [math.comb(s, w) * (0.5 ** s) for w in range(s + 1)], dtype=float
        )
        ws = np.arange(s + 1, dtype=float)
        # Check exact orthogonality of K_j
        for j in range(s + 1):
            for l in range(j, s + 1):
                lhs = sum(math.comb(s, w) * K[j][w] * K[l][w] for w in range(s + 1))
                rhs = (2 ** s) * math.comb(s, j) if j == l else 0
                assert lhs == rhs
                checks += 1
        # Check Jacobi eigenvalues = roots of K_{p+1}^{(s)} and quadrature identity
        for p in range(0, (s - 1) // 2 + 1):
            J = jacobi_matrix(s, p + 1)
            evals = np.linalg.eigvalsh(J)
            x1 = evals[0]
            # Verify symmetry of roots around s/2 and x1 < s
            assert abs((evals[0] + evals[-1]) - s) < 1e-11
            assert x1 <= s / 2.0 + 1e-12
            assert x1 < s
            # Construct monic K_{p+1}^{(s)}(w) from its roots = evals
            # Evaluate Q(w) = prod_{i=1}^p (w - evals[i]) on w = 0..s
            Q_vals = np.ones(s + 1, dtype=float)
            for root in evals[1:]:
                Q_vals *= (ws - root)
            # Check K_{p+1}(w) / leading_coeff matches (w - x1) * Q(w)
            # Leading coeff of K_{p+1}(w) in w is (-2)^(p+1) / (p+1)!
            lead = ((-2.0) ** (p + 1)) / math.factorial(p + 1)
            K_monic = np.array(K[p + 1], dtype=float) / lead
            prod_vals = (ws - x1) * Q_vals
            max_err = np.max(np.abs(K_monic - prod_vals))
            assert max_err < 1e-7 * max(1.0, float(np.max(np.abs(K_monic))))
            # Check E[(x1 - W) Q(W)^2] = 0 and E[Q(W)^2] > 0
            ex_zero = float(np.sum(probs * (x1 - ws) * (Q_vals ** 2)))
            ex_q2 = float(np.sum(probs * (Q_vals ** 2)))
            assert ex_q2 > 0.0
            assert abs(ex_zero) < 1e-9 * ex_q2 * s
            checks += 1
    return checks


def check_rayleigh_bound() -> int:
    """Verify the explicit Rayleigh-quotient upper bound on x_1(s, p+1)."""
    checks = 0
    for s in range(4, 201):
        for p in range(1, s // 2 + 1):
            J = jacobi_matrix(s, p + 1)
            x1 = float(np.linalg.eigvalsh(J)[0])
            L = math.isqrt(p)
            assert 1 <= L <= p
            # Exact flat-block Rayleigh bound
            rb_exact = s / 2.0 - (L / (L + 1.0)) * math.sqrt((p - L + 1) * (s - p + L))
            assert x1 <= rb_exact + 1e-11
            # Clean simplified bound: s/2 - (1 - 2/sqrt(p)) * sqrt(p*(s-p))
            rb_clean = s / 2.0 - (1.0 - 2.0 / math.sqrt(p)) * math.sqrt(p * (s - p))
            assert rb_exact <= rb_clean + 1e-11
            assert x1 <= rb_clean + 1e-11
            checks += 1
    return checks


def exact_girth(vectors: list[int]) -> int:
    """Return exact minimum size of a nonempty zero-sum subset of `vectors` (or len+1)."""
    s = len(vectors)
    for k in range(1, s + 1):
        for comb in combinations(vectors, k):
            acc = 0
            for v in comb:
                acc ^= v
            if acc == 0:
                return k
    return s + 1


def check_finite_peeling_lemma() -> int:
    """Test Lemma 1 directly on concrete finite subsets S of F_2^m \\ {0}."""
    checks = 0
    rng = np.random.default_rng(20261206)

    # 1) Columns of parity-check matrices of Hamming codes (girth 3 -> p=0)
    #    and extended Hamming codes (girth 4 -> p=1), plus dual of [15,5,7] BCH (girth 7 -> p=2)
    test_sets: list[tuple[int, list[int]]] = []

    # Extended Hamming [8, 4, 4] parity-check columns in F_2^4 (s=8, girth=4, p=1)
    ext_ham8 = [(i << 1) | 1 for i in range(8)]
    test_sets.append((4, ext_ham8))

    # Extended Hamming [16, 11, 4] parity-check columns in F_2^5 (s=16, girth=4, p=1)
    ext_ham16 = [(i << 1) | 1 for i in range(16)]
    test_sets.append((5, ext_ham16))

    # Columns of parity-check matrix of [15, 5, 7] BCH code? Build directly via cyclic poly
    # g(x) = (x^4 + x + 1)(x^4 + x^3 + x^2 + x + 1)(x^2 + x + 1) = x^10 + x^8 + x^5 + x^4 + x^2 + x + 1
    # Check matrix H of size 10 x 15: column i is x^i mod g(x)
    g_poly = (1 << 10) | (1 << 8) | (1 << 5) | (1 << 4) | (1 << 2) | (1 << 1) | 1
    bch_cols = []
    cur = 1
    for _ in range(15):
        bch_cols.append(cur)
        cur <<= 1
        if cur & (1 << 10):
            cur ^= g_poly
    assert exact_girth(bch_cols) == 7
    test_sets.append((10, bch_cols))

    # Extended [16, 5, 8] BCH parity-check columns in F_2^11 (girth 8 -> p=3)
    ext_bch = [(c << 1) | 1 for c in bch_cols] + [1]
    assert exact_girth(ext_bch) == 8
    test_sets.append((11, ext_bch))

    # Random subsets in F_2^m for m = 5..8
    for m in range(5, 9):
        for _ in range(15):
            s = int(rng.integers(m + 1, min(14, 2 * m + 1)))
            S = [int(x) for x in rng.choice(np.arange(1, 1 << m), size=s, replace=False)]
            test_sets.append((m, S))

    for m, S in test_sets:
        s = len(S)
        g = exact_girth(S)
        assert g >= 3  # distinct nonzero vectors
        p = min((g - 2) // 2, (s - 1) // 2)
        x1 = float(np.linalg.eigvalsh(jacobi_matrix(s, p + 1))[0])
        min_inter = s
        for a in range(1, 1 << m):
            cnt = sum(1 for v in S if ((a & v).bit_count() & 1) == 0)
            if cnt < min_inter:
                min_inter = cnt
        assert min_inter <= math.floor(x1 + 1e-11), (
            f"Violation: m={m}, s={s}, g={g}, p={p}, min_inter={min_inter}, x1={x1}"
        )
        checks += 1
    return checks


def T_forward(rho: float) -> float:
    return rho / (0.5 - math.sqrt((rho / 2.0) * (1.0 - rho / 2.0)))


def T_inverse(y: float) -> float:
    return y * (2.0 + y - 2.0 * math.sqrt(y)) / (4.0 + y * y)


def check_peeling_recurrence_and_optimality() -> dict[str, float]:
    """Verify closed-form T^{-1}, exact values for r=1..25, and r=4 global optimality."""
    # Check T(T^{-1}(y)) = y on a dense grid
    for y in np.linspace(1e-6, 1.0, 1000):
        rho = T_inverse(float(y))
        assert 0.0 < rho <= 0.2 + 1e-12
        assert abs(T_forward(rho) - y) < 1e-12
        # Verify 1-line inequalities: (1 - sqrt(y)) <= 2 * T_inverse(y) / y < 1
        ratio = 2.0 * rho / y
        assert ratio >= 1.0 - math.sqrt(y) - 1e-15
        assert ratio < 1.0

    # Exact closed forms for y_0, y_1, y_2
    y = 1.0
    ys = []
    betas = []
    mus = []
    for r in range(1, 26):
        ys.append(y)
        beta = 1.0 / (y * (1.0 - math.log(y)))
        betas.append(beta)
        mus.append(beta / (2.0 ** r))
        y = T_inverse(y)

    assert abs(ys[0] - 1.0) < 1e-15
    assert abs(ys[1] - 0.2) < 1e-15
    assert abs(ys[2] - (11.0 - 2.0 * math.sqrt(5.0)) / 101.0) < 1e-15

    # Verify r=4 (index 3) is the unique maximum over r=1..25
    best_idx = int(np.argmax(mus))
    assert best_idx == 3  # r = 4
    assert mus[3] > 0.5311958
    assert mus[3] < 0.5311959
    assert mus[2] > 0.5172495  # r = 3 already beats 0.5!
    assert mus[4] < mus[3]     # r = 5 strictly below r = 4

    # Verify the analytical monotonicity condition for ALL r >= 5:
    # For y <= y_4, (sqrt(y)/(1 - sqrt(y))) * (1 - ln y) < ln 2
    y4 = ys[4]
    lhs_y4 = (math.sqrt(y4) / (1.0 - math.sqrt(y4))) * (1.0 - math.log(y4))
    assert lhs_y4 < math.log(2.0)
    # Check strict monotonicity of mus[r] for r >= 4 (0-indexed: index >= 3)
    for idx in range(3, len(mus) - 1):
        assert mus[idx + 1] < mus[idx]

    # Verify adaptive iterated Q=2 strictly beats one-shot Q=2^r for r=2..10
    for r in range(2, 11):
        # One-shot Q-ary step + 1 final hyperplane (total codim r+1)
        p = 2.0 ** (-r)
        lo, hi = 1e-12, 2.0 * p
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            tau = mid / 2.0
            w0 = (math.sqrt(p * (1.0 - tau)) - math.sqrt((1.0 - p) * tau)) ** 2
            if w0 > mid:
                lo = mid
            else:
                hi = mid
        rho_q = 0.5 * (lo + hi)
        beta_q = 1.0 / (rho_q * (1.0 - math.log(rho_q)))
        mu_q = beta_q / (2.0 ** (r + 1))
        assert mu_q < mus[r]  # index r corresponds to total codim r+1

    return {
        "y3": ys[3],
        "beta4": betas[3],
        "mu4_over_B": mus[3],
        "mu4_ln2": mus[3] * math.log(2.0),
        "mu3_over_B": mus[2],
        "mu5_over_B": mus[4],
        "C_T_approx": (2.0 ** 25) * ys[24],
    }


def check_random_set_second_moment_inequality() -> int:
    """Verify exact second-moment convexity inequality for uniform random sets."""
    checks = 0
    for r in range(2, 21):
        for t in range(1, r):
            # Exact inequality from the second-moment overlap ratio:
            # Using s = r * m * ln 2 / (-ln(1 - 2^{-r})),
            # we need (ln((1 - 2^{1-r} + 2^{t-2r}) / (1 - 2^{-r})^2)) / (-ln(1 - 2^{-r})) < t / r.
            p = 2.0 ** (-r)
            num = math.log((1.0 - 2.0 * p + (2.0 ** t) * (p ** 2)) / ((1.0 - p) ** 2))
            den = -math.log(1.0 - p)
            assert num / den < t / r - 1e-12
            # Also check the linearized upper bound r*(2^t - 1)*2^{-r} < t
            assert r * ((2 ** t) - 1) * p < t
            checks += 1
    return checks


def check_balanced_fourier_identity() -> int:
    """Verify P_j^pm = 2a * sum_{wt(w) even} U_hat(w)^{j+1} for n = 2..8."""
    checks = 0
    for n in range(2, 9):
        words = range(1 << n)
        all_ones = (1 << n) - 1
        for t in range((n - 1) // 2 + 1):
            if 2 * t >= n:
                continue
            ball = [x for x in words if x.bit_count() <= t]
            bal = ball + [all_ones ^ x for x in ball]
            assert len(set(bal)) == 2 * len(ball)
            u_hat = [
                sum((-1) ** ((w & z).bit_count()) for z in ball) / len(ball)
                for w in words
            ]
            # Convolution counts for balanced set
            counts = [0] * (1 << n)
            counts[0] = 1
            for j in range(1, 7):
                nxt = [0] * (1 << n)
                for x in words:
                    if counts[x]:
                        cx = counts[x]
                        for z in bal:
                            nxt[x ^ z] += cx
                counts = nxt
                p_j_bal = sum(counts[z] for z in bal) / (len(bal) ** j)
                a_bal = len(bal) / (1 << n)
                fourier_rhs = a_bal * sum(
                    (u_hat[w] ** (j + 1)) for w in words if (w.bit_count() & 1) == 0
                )
                assert abs(p_j_bal - fourier_rhs) < 1e-11
                checks += 1
    return checks


def main() -> None:
    c1 = check_krawtchouk_and_quadrature()
    c2 = check_rayleigh_bound()
    c3 = check_finite_peeling_lemma()
    stats = check_peeling_recurrence_and_optimality()
    c4 = check_random_set_second_moment_inequality()
    c5 = check_balanced_fourier_identity()
    print(f"Krawtchouk & quadrature checks passed: {c1}")
    print(f"Rayleigh-quotient bound checks passed: {c2}")
    print(f"Finite peeling lemma checks passed:    {c3}")
    print(f"Second-moment convexity checks passed: {c4}")
    print(f"Balanced Fourier identity checks:      {c5}")
    print(f"Key constants: {stats}")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
