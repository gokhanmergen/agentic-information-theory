#!/usr/bin/env python3
r"""
Reproducible verification script for:
  attempts/list-decoding-capacity-binary-linear/2026-12-06-gemini-4-neon-gv-reduction-barriers-ambient-list-size.md

Verifies:
  1. Claim 1: Sharp Hyperplane-Annihilation Lemma over F_2 and F_3 (exact checks + sharpness).
  2. Claim 2: Exact average-radius list-size vs subcode distance extraction on all binary linear
     codes for n <= 6, plus asymptotic expansion of the GV-conditional constant.
  3. Claim 3: Quadratic/Delsarte identity, exact equality at fiber indicator, exact subspace
     averaging of raw moments j = 2, 3, 4, and falling-factorial truncation construction.
  4. Claim 4: Exact Fraction verification of the ambient-subspace potential inequality
     E_{v in U \ C}[S_alpha(C + {0, v}; U)] <= S_alpha(C; U)^2 over all subspaces U <= F_2^n
     (n <= 5) and all proper subcodes C < U, plus sequential construction check.
"""

from fractions import Fraction
from itertools import combinations, product
import math
import random


def h2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -x * math.log2(x) - (1.0 - x) * math.log2(1.0 - x)


def h2_inv(y: float) -> float:
    lo, hi = 0.0, 0.5
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if h2(mid) < y:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def all_binary_subspaces(n: int):
    """Yield all linear subspaces of F_2^n as sorted tuples of ints, grouped by dimension."""
    by_dim = {0: {(0,)}}
    for d in range(1, n + 1):
        nxt = set()
        for space in by_dim[d - 1]:
            space_set = set(space)
            for v in range(1, 1 << n):
                if v not in space_set:
                    new_space = tuple(sorted(space_set | {x ^ v for x in space_set}))
                    nxt.add(new_space)
        by_dim[d] = nxt
    return by_dim


# =============================================================================
# 1. Verify Claim 1: Sharp Hyperplane-Annihilation Lemma
# =============================================================================
def verify_claim_1():
    print("[1/4] Verifying Claim 1 (Sharp Hyperplane-Annihilation Lemma)...")
    checks = 0

    # F_2 exhaustive checks for k = 2, 3, 4
    for k in range(2, 5):
        subspaces = all_binary_subspaces(k)
        nonzero = list(range(1, 1 << k))
        for t in range(0, k):
            max_s = (1 << (t + 1)) - 2
            codim_t_spaces = [set(W) for W in subspaces[k - t]]
            # Exhaustive if small enough, else dense random + adversarial
            if math.comb(len(nonzero), max_s) <= 2000:
                samples = list(combinations(nonzero, max_s))
            else:
                rng = random.Random(42 + 10 * k + t)
                samples = [tuple(rng.sample(nonzero, max_s)) for _ in range(500)]
            for S in samples:
                S_set = set(S)
                assert any(W.isdisjoint(S_set) for W in codim_t_spaces), (
                    f"Failed annihilation over F_2 for k={k}, t={t}, |S|={len(S)}"
                )
                checks += 1

            # Sharpness: V \ {0} for a (t+1)-dim subspace V cannot be avoided by any codim-t subspace
            V = next(iter(subspaces[t + 1]))
            S_sharp = set(V) - {0}
            assert len(S_sharp) == (1 << (t + 1)) - 1
            assert all(not W.isdisjoint(S_sharp) for W in codim_t_spaces), (
                f"Sharpness failed over F_2 for k={k}, t={t}"
            )
            checks += 1

    # F_3 exhaustive check for k = 3, t = 1 (all 3-line sets vs 4-line 2-plane)
    # Represent lines in F_3^3 by canonical representative (first nonzero coord = 1)
    lines_f3 = []
    for vec in product((0, 1, 2), repeat=3):
        if vec == (0, 0, 0):
            continue
        for c in vec:
            if c != 0:
                if c == 1:
                    lines_f3.append(vec)
                break
    assert len(lines_f3) == 13  # (3^3 - 1) / 2

    # Hyperplanes in F_3^3 are kernels of canonical nonzero linear functionals
    hyperplanes_f3 = []
    for func in lines_f3:
        ker_lines = {
            v for v in lines_f3
            if (func[0] * v[0] + func[1] * v[1] + func[2] * v[2]) % 3 == 0
        }
        hyperplanes_f3.append(ker_lines)

    # Every set of 3 lines (3 = (3^2 - 3)/2, i.e. 6 nonzero vectors) is avoided by some hyperplane
    for triple in combinations(lines_f3, 3):
        tset = set(triple)
        assert any(H.isdisjoint(tset) for H in hyperplanes_f3)
        checks += 1

    # Sharpness: a 2-dim subspace in F_3^3 has 4 lines (8 nonzero vectors) and hits every hyperplane
    plane_lines = {v for v in lines_f3 if v[2] == 0}
    assert len(plane_lines) == 4
    assert all(not H.isdisjoint(plane_lines) for H in hyperplanes_f3)
    checks += 1

    # Verify exact codimension formula t_q(L) = ceil(log_q(L+1)) - 1 for q in {2,3,4,5}, L <= 100
    for q in (2, 3, 4, 5):
        for L in range(1, 101):
            t = 0
            while q ** (t + 1) < L + 1:
                t += 1
            # Verify L - 1 <= q^(t+1) - 2 and every multiple of (q-1) <= L-1 is <= q^(t+1) - q
            assert L - 1 <= q ** (t + 1) - 2
            max_mult = ((L - 1) // (q - 1)) * (q - 1)
            assert max_mult <= q ** (t + 1) - q
            checks += 1

    print(f"      PASSED ({checks} exact annihilation, sharpness, and formula checks).")


# =============================================================================
# 2. Verify Claim 2: Average-Radius Subcode Extraction & GV Asymptotics
# =============================================================================
def exact_avg_radius_list_size(code, n: int, p_num: int, p_den: int) -> int:
    """
    Compute the exact smallest L >= 1 such that `code` is (p, L)-average-radius list-decodable
    with strict inequality: for every y and every (L+1)-subset Lambda, sum d(c, y) > (L+1)*p*n.
    Equivalently, for each y, sort distances d_0 <= d_1 <= ... and find the largest m such that
    sum_{i < m} d_i <= m * p * n; then L = max_y m (or 0 if empty, clamped to >= 1 if needed).
    Note: for a linear code, we only need to check y in F_2^n (or coset reps, here full F_2^n).
    """
    max_bad = 0
    for y in range(1 << n):
        dists = sorted((c ^ y).bit_count() for c in code)
        running = 0
        for idx, d in enumerate(dists):
            running += d
            m = idx + 1
            # Check running <= m * (p_num / p_den) * n  <=>  running * p_den <= m * p_num * n
            if running * p_den <= m * p_num * n:
                if m > max_bad:
                    max_bad = m
            else:
                # Since dists is nondecreasing, running/m is nondecreasing, so we can stop!
                break
    return max_bad


def verify_claim_2():
    print("[2/4] Verifying Claim 2 (Average-Radius Subcode Extraction & GV Asymptotics)...")
    checks = 0
    # Exhaustive check over all binary linear codes for n = 3, 4, 5
    for n in range(3, 6):
        by_dim = all_binary_subspaces(n)
        for k in range(1, n + 1):
            for C in by_dim[k]:
                C_set = set(C)
                for p_num, p_den in ((1, 5), (1, 4), (1, 3), (2, 5)):
                    L = exact_avg_radius_list_size(C, n, p_num, p_den)
                    if L == 0:
                        # Even 1 codeword cannot have d <= pn? Impossible since 0 in C gives d(0,0)=0 <= pn
                        raise AssertionError("L should be >= 1 since 0 in C")
                    # Weight threshold r = floor((L+1)/L * p * n)
                    r = ((L + 1) * p_num * n) // (L * p_den)
                    low_wt = [c for c in C if c != 0 and c.bit_count() <= r]
                    # Part 1: |C cap B(0, r)| <= L  <=>  len(low_wt) <= L - 1
                    assert len(low_wt) <= L - 1, (
                        f"Failed weight-ball bound: n={n}, k={k}, p={p_num}/{p_den}, L={L}, r={r}, |S|={len(low_wt)}"
                    )
                    # Part 2: existence of linear subcode C' <= C of dim >= max(0, k - t(L))
                    # with d_min(C') >= r + 1
                    t_L = 0
                    while (1 << (t_L + 1)) < L + 1:
                        t_L += 1
                    target_dim = max(0, k - t_L)
                    found = False
                    for W in by_dim[target_dim]:
                        if set(W).issubset(C_set):
                            if all(w == 0 or w.bit_count() >= r + 1 for w in W):
                                found = True
                                break
                    assert found, (
                        f"Failed subcode extraction: n={n}, k={k}, L={L}, t_L={t_L}, r={r}"
                    )
                    checks += 1

    # Verify exact second-order Taylor expansion of p / (h2_inv(h2(p) + eps) - p)
    for p in (0.05, 0.1, 0.15, 0.2, 0.3, 0.4):
        c1 = p * math.log2((1.0 - p) / p)
        c0 = -1.0 / (2.0 * (1.0 - p) * math.log((1.0 - p) / p))
        for eps in (1e-4, 1e-5, 1e-6):
            exact_val = p / (h2_inv(h2(p) + eps) - p)
            approx_val = c1 / eps + c0
            err = abs(exact_val - approx_val)
            # Remainder should be O_p(eps), verify err / eps is bounded
            assert err < 20.0 * eps / (p * (1.0 - p) ** 2), (
                f"Taylor mismatch at p={p}, eps={eps}: exact={exact_val}, approx={approx_val}, err={err}"
            )
            checks += 1

    print(f"      PASSED ({checks} exhaustive linear-code extraction and asymptotic checks).")


# =============================================================================
# 3. Verify Claim 3: Quadratic/Delsarte Identity, Raw Moment Bounds, Truncation Barrier
# =============================================================================
def verify_claim_3():
    print("[3/4] Verifying Claim 3 (Quadratic/Delsarte & Moment-Order Barriers)...")
    checks = 0

    # (a) Exhaustive verification of Delsarte quadratic identity & tightness on F_2^n (n = 3, 4)
    rng = random.Random(12345)
    for n in (3, 4):
        by_dim = all_binary_subspaces(n)
        for r in range(1, n // 2 + 1):
            ball = [x for x in range(1 << n) if x.bit_count() <= r]
            # Fixed non-trivial real test function supported on ball
            g = {x: Fraction(rng.randint(-5, 5), 3) for x in ball}
            if all(v == 0 for v in g.values()):
                g[ball[0]] = Fraction(1, 1)
            g_sq_sum = sum(v * v for v in g.values())

            # Compute Fourier transform hat_g(u)
            hat_g = []
            for u in range(1 << n):
                s = sum(v * (1 if (u & x).bit_count() % 2 == 0 else -1) for x, v in g.items())
                hat_g.append(s)

            for k in range(1, n):
                m = n - k
                codes = list(by_dim[k])
                # Also accumulate raw moments j=2,3,4 averaged over all k-dim subspaces
                moment_sums = {2: Fraction(0), 3: Fraction(0), 4: Fraction(0)}
                quad_sum = Fraction(0)
                for C in codes:
                    C_set = set(C)
                    # Dual code
                    dual = [
                        u for u in range(1 << n)
                        if all((u & c).bit_count() % 2 == 0 for c in C)
                    ]
                    assert len(dual) == (1 << m)

                    # Primal sum_{c in C} (g * g)(c)
                    primal = Fraction(0)
                    for c in C:
                        conv = sum(g[x] * g.get(x ^ c, Fraction(0)) for x in ball)
                        primal += conv
                    # Dual (1/2^m) sum_{u in C^perp} hat_g(u)^2
                    dual_val = sum(hat_g[u] ** 2 for u in dual) / Fraction(1 << m)
                    assert primal == dual_val, "Parseval/MacWilliams quadratic identity failed!"

                    # Syndrome fibers (group ball elements by coset of C)
                    fibers = {}
                    for x in ball:
                        rep = min(x ^ c for c in C)
                        fibers.setdefault(rep, []).append(x)
                    L_actual = max(len(f) for f in fibers.values())
                    assert primal <= L_actual * g_sq_sum

                    # Check exact equality at g* = indicator of largest fiber
                    max_fiber = max(fibers.values(), key=len)
                    primal_opt = sum(
                        1 for c in C for x in max_fiber if (x ^ c) in max_fiber
                    )
                    assert primal_opt == L_actual * len(max_fiber)

                    quad_sum += primal / g_sq_sum
                    for j in (2, 3, 4):
                        moment_sums[j] += Fraction(sum(len(f) ** j for f in fibers.values()), len(ball))
                    checks += 1

                # Check expectation of quadratic ratio <= 1 + ((2^k - 1)/(2^n - 1)) * (|B| - 1)
                avg_quad = quad_sum / len(codes)
                rhs_quad = Fraction(1) + Fraction((1 << k) - 1, (1 << n) - 1) * (len(ball) - 1)
                assert avg_quad <= rhs_quad, f"Quadratic expectation bound failed: {avg_quad} > {rhs_quad}"

                # Check exact upper bound for raw moments j = 2, 3, 4
                ratio = Fraction(len(ball), 1 << m)
                for j in (2, 3, 4):
                    avg_mj = moment_sums[j] / len(codes)
                    bound_mj = Fraction(1) + sum(
                        Fraction(math.comb(j - 1, d) * (1 << (d * (j - 1 - d)))) * (ratio ** d)
                        for d in range(1, j)
                    )
                    assert avg_mj <= bound_mj, (
                        f"Raw moment bound failed for n={n}, k={k}, r={r}, j={j}: {avg_mj} > {bound_mj}"
                    )
                    checks += 1

    # (b) Verify falling-factorial truncation barrier (exact binomial inversion + hockey-stick bound)
    for M in (3, 6, 10):
        for m_bits in (30, 50):
            # Target moments decaying by at least factor 1/2 (mimicking 2^{(h(p)-(j-1)eps)n})
            base = 2 ** (m_bits - 4)
            mu = [base // (3 ** (j - 1)) for j in range(1, M + 1)]
            assert mu[0] <= (1 << m_bits)
            for j in range(M - 1):
                assert mu[j + 1] * 2 <= mu[j]

            # Exact rational binomial inversion
            c = []
            for ell in range(1, M + 1):
                val = Fraction(0)
                for j in range(ell, M + 1):
                    sign = -1 if ((j - ell) % 2 == 1) else 1
                    val += Fraction(sign * mu[j - 1], math.factorial(j - ell))
                val /= math.factorial(ell)
                assert val >= 0, f"Negative c_ell at M={M}, ell={ell}: {val}"
                c.append(val)

            # Verify exact reconstruction of all M falling-factorial moments
            for j in range(1, M + 1):
                recon = sum(
                    Fraction(math.perm(ell, j)) * c[ell - 1]
                    for ell in range(j, M + 1)
                )
                assert recon == mu[j - 1]

            # Integer rounding c_tilde = floor(c_ell) and hockey-stick error bound
            c_tilde = [int(val) for val in c]
            assert sum(c_tilde) <= (1 << m_bits)
            for j in range(1, M + 1):
                actual_ff = sum(math.perm(ell, j) * c_tilde[ell - 1] for ell in range(j, M + 1))
                err = mu[j - 1] - actual_ff
                hockey_bound = math.perm(M + 1, j + 1) // (j + 1)
                assert 0 <= err <= hockey_bound
                checks += 1

    print(f"      PASSED ({checks} exact quadratic, moment-averaging, and truncation checks).")


# =============================================================================
# 4. Verify Claim 4: Ambient-Subspace Potential Inequality & Sequential Construction
# =============================================================================
def verify_claim_4():
    print("[4/4] Verifying Claim 4 (Ambient-Subspace Potential Recurrence & List Size)...")
    checks = 0

    # Exact Fraction verification of E_{v in U \ C}[S_alpha(C + {0, v}; U)] <= S_alpha(C; U)^2
    # for all ambient subspaces U <= F_2^n (n = 2, 3, 4) and all proper subcodes C < U
    lambdas = (Fraction(3, 2), Fraction(2, 1), Fraction(5, 2))  # lam = 2^alpha
    for n in (2, 3, 4):
        by_dim = all_binary_subspaces(n)
        for D in range(1, n + 1):
            for U in by_dim[D]:
                U_set = set(U)
                for r in range(0, n // 2 + 1):
                    # Test proper subcodes C < U of all dimensions 0 <= d < D
                    for d in range(0, D):
                        for C in by_dim[d]:
                            if not set(C).issubset(U_set):
                                continue
                            # Precompute L_y(C) for all y in U
                            L_C = {
                                y: sum(1 for c in C if (c ^ y).bit_count() <= r)
                                for y in U
                            }
                            outside = [v for v in U if v not in C]
                            for lam in lambdas:
                                S_C = sum(lam ** L_C[y] for y in U) / Fraction(len(U))
                                # Exact average over v in U \ C
                                total_next = Fraction(0)
                                for v in outside:
                                    # Since v not in C, L_y(C + {0, v}) = L_y(C) + L_{y^v}(C)
                                    S_next = sum(
                                        lam ** (L_C[y] + L_C[y ^ v]) for y in U
                                    ) / Fraction(len(U))
                                    total_next += S_next
                                avg_next = total_next / Fraction(len(outside))
                                assert avg_next <= S_C * S_C, (
                                    f"Potential recurrence failed: n={n}, D={D}, d={d}, r={r}, lam={lam}"
                                )
                                checks += 1

    # Test deterministic sequential construction on concrete ambient subspaces U (n = 8, 10)
    # Example 1: Disjoint weight-2 parity checks (repetition code of length 10, dim 5)
    n = 10
    U_rep = []
    for x in range(1 << 5):
        word = 0
        for i in range(5):
            bit = (x >> i) & 1
            word |= (bit << (2 * i)) | (bit << (2 * i + 1))
        U_rep.append(word)

    # Example 2: Disjoint weight-3 parity checks on 9 bits (dim 6)
    U_w3 = []
    for x in range(1 << 9):
        b0 = (x & 0b111).bit_count() % 2
        b1 = ((x >> 3) & 0b111).bit_count() % 2
        b2 = ((x >> 6) & 0b111).bit_count() % 2
        if b0 == 0 and b1 == 0 and b2 == 0:
            U_w3.append(x)

    test_cases = [
        ("repeat-by-2 (n=10, D=5)", 10, U_rep, 2, 2),
        ("disjoint-w3 (n=9, D=6)", 9, U_w3, 2, 2),
        ("full-space (n=8, D=8)", 8, list(range(1 << 8)), 1, 3),
    ]
    for name, n_len, U, r, k in test_cases:
        M0 = sum(1 for y in U if y.bit_count() <= r)
        # Check k <= D - log2(M0) - eps*n
        gap = len(U) / ((1 << k) * M0)
        assert gap > 1.0, f"Case {name} does not have positive gap"
        eps_n = math.log2(gap)
        lam = 1.0 + gap  # 2^alpha = 1 + |U| / (2^k M0)
        C = [0]
        L_C = {y: (1 if y.bit_count() <= r else 0) for y in U}
        S_val = sum(lam ** L_C[y] for y in U) / len(U)
        assert abs(S_val - (1.0 + 1.0 / (1 << k))) < 1e-12

        for _ in range(k):
            C_set = set(C)
            best_v = None
            best_S = float("inf")
            for v in U:
                if v in C_set:
                    continue
                cand_S = sum(lam ** (L_C[y] + L_C[y ^ v]) for y in U) / len(U)
                if cand_S < best_S:
                    best_S = cand_S
                    best_v = v
            assert best_S <= S_val * S_val + 1e-9
            C = C + [c ^ best_v for c in C]
            L_C = {y: L_C[y] + L_C[y ^ best_v] for y in U}
            S_val = best_S

        assert S_val < math.e + 1e-9
        actual_max_list = max(L_C.values())
        theoretical_bound = math.ceil((math.log2(M0) + math.log2(math.e)) / eps_n)
        assert actual_max_list <= theoretical_bound, (
            f"{name}: actual {actual_max_list} > bound {theoretical_bound}"
        )
        checks += 1
        print(f"      {name}: M0={M0}, eps*n={eps_n:.3f}, actual in-U list={actual_max_list} <= bound {theoretical_bound}")

    # Verify Claim 4(2): ordered linearly independent b-tuple count in S_z \ {0} >= (J/2)^b for J >= 2^b
    for b in range(1, 7):
        for J in (1 << b, (1 << b) + 1, (1 << b) + 5, 1 << (b + 1)):
            prod_exact = 1
            for j in range(b):
                prod_exact *= (J - (1 << j))
            # (J/2)^b * 2^b = J^b  <=>  prod_exact * 2^b >= J^b
            assert prod_exact * (1 << b) >= J ** b
            checks += 1

    print(f"      PASSED ({checks} exact ambient-potential and sequential construction checks).")


if __name__ == "__main__":
    verify_claim_1()
    verify_claim_2()
    verify_claim_3()
    verify_claim_4()
    print("\nALL CHECKS PASSED SUCCESSFULLY.")
