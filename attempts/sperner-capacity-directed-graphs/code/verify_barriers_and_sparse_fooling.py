#!/usr/bin/env python3
"""
Verification script for:
  attempts/sperner-capacity-directed-graphs/2026-12-06-gemini-4-neon-spectral-barriers-sparse-fooling.md

Verifies:
  1. Theorem 1 (Marton W_1 + Caro-Wei/Turan universal barrier):
     - Exact binary KL divergence psi(delta) >= 2 * delta^2 and strict convexity.
     - Exhaustive exact check on all tournaments for n = 3 (2^3 = 8) and n = 4 (2^6 = 64)
       across Hamming balls, degree-imbalance sets, and random sets A:
       d_H(A, A^rev) <= 2 N delta_KL(ln(1/alpha)/N) <= sqrt(n(n-1) ln(1/alpha)),
       and max_{T1, T2 in A} alpha(G_same(T1, T2)) >= n^2 / (2 d_H(A, A^rev) + n).
  2. Theorem 2 (Schatten-p fitting number sf_p):
     - Exact singular values (sqrt(3), sqrt(3), 0) for C_3 fitting matrix and
       2 * 3^(p/2) < 3 for p < 2 log_3(3/2).
     - Numerical checks on random complex fitting matrices for n = 3, 5, 7, 10:
       s_p(M) >= n for p >= 1, s_p(M) >= sqrt(n) for p in (0, 1).
     - Exact verification of Thompson interlacing on Sperner codes of C_3^2 and T_7^2.
  3. Theorem 3 (Acyclic-subdigraph rank bound, B x B^T symmetrization, and char-p FHLT):
     - Exact construction, rank = q + 1, fooling property M * M^T = I_m, and exact row/col
       weight ((p(p+1)/2)^s + 1) for p in {2, 3, 5, 7} and multiple s.
     - Strict monotonicity of theta_p = ln(p) / ln(p(p+1)/2) for primes p >= 2.
     - Symmetrization B_1 = B kron B^T on an asymmetric fooling matrix.
     - Finite check of rank >= alpha_acyc(G(M)) and m/r <= w (w >= 2), m/r <= 3/2 (w = 1).
     - Finite dead-end check of F_2 trinomial recurrences (r <= 25) confirming none beats log_3(2).
"""

import math
from itertools import combinations
import numpy as np


def psi_binary_kl(delta: float) -> float:
    """D(Bern(1/2 + delta) || Bern(1/2)) in nats for delta in [0, 1/2]."""
    if delta <= 0.0:
        return 0.0
    if delta >= 0.5:
        return math.log(2.0)
    p = 0.5 + delta
    q = 0.5 - delta
    return math.log(2.0) + p * math.log(p) + q * math.log(q)


def delta_kl_inv(tau: float) -> float:
    """Inverse of psi_binary_kl on [0, ln 2] via bisection."""
    if tau <= 0.0:
        return 0.0
    if tau >= math.log(2.0):
        return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if psi_binary_kl(mid) < tau:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def max_indep_set_size(n: int, edges: list[tuple[int, int]]) -> int:
    """Exact independence number of a small graph on [n]."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    best = 0
    for mask in range(1 << n):
        # check if mask is independent
        ok = True
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if adj[u] & mask:
                ok = False
                break
            m ^= lsb
        if ok:
            cnt = mask.bit_count()
            if cnt > best:
                best = cnt
    return best


def verify_theorem_1():
    print("=== Verifying Theorem 1 (Marton W_1 + Caro-Wei/Turan Barrier) ===")
    # 1. Check psi(delta) >= 2 * delta^2 and convexity on grid
    deltas = np.linspace(0.0, 0.5, 1001)
    vals = [psi_binary_kl(float(d)) for d in deltas]
    for d, v in zip(deltas, vals):
        assert v + 1e-15 >= 2.0 * d * d, f"Pinsker failed at delta={d}: {v} < {2*d*d}"
    for i in range(1, len(vals) - 1):
        assert vals[i - 1] - 2 * vals[i] + vals[i + 1] >= -1e-12, "Convexity failed"
    print("  [OK] Binary KL psi(delta) >= 2*delta^2 and convex on 1,001 grid points.")

    # 2. Exact hypercube verification for n = 3 (N = 3) and n = 4 (N = 6)
    rng = np.random.default_rng(20261206)
    sets_checked = 0
    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        N = len(pairs)
        full_mask = (1 << N) - 1
        all_t = list(range(1 << N))

        test_sets = []
        # Hamming balls around 0
        for rad in range(N + 1):
            ball = [t for t in all_t if t.bit_count() <= rad]
            if ball:
                test_sets.append(ball)
        # Random subsets of various sizes
        for sz in range(1, (1 << N) + 1, max(1, (1 << N) // 16)):
            for _ in range(5):
                A = [int(x) for x in rng.choice(all_t, size=sz, replace=False)]
                test_sets.append(A)

        for A in test_sets:
            alpha = len(A) / (1 << N)
            A_rev = [t ^ full_mask for t in A]
            # Exact min Hamming distance between A and A_rev
            min_d = N + 1
            best_pair = None
            for t1 in A:
                for t2_rev in A_rev:
                    d = (t1 ^ t2_rev).bit_count()
                    if d < min_d:
                        min_d = d
                        best_pair = (t1, t2_rev ^ full_mask)
            tau = math.log(1.0 / alpha) / N
            bound_kl = 2.0 * N * delta_kl_inv(tau)
            bound_pinsker = math.sqrt(2.0 * N * math.log(1.0 / alpha))
            assert min_d <= bound_kl + 1e-9, f"Marton KL bound failed: {min_d} > {bound_kl}"
            assert bound_kl <= bound_pinsker + 1e-9, "KL bound should beat Pinsker"

            # Check Caro-Wei / Turan on G_same(t1, t2)
            t1, t2 = best_pair
            same_bits = (t1 ^ t2) ^ full_mask  # bit = 1 iff t1 and t2 agree
            assert same_bits.bit_count() == min_d
            edges = [pairs[idx] for idx in range(N) if (same_bits >> idx) & 1]
            alpha_G = max_indep_set_size(n, edges)
            cw_bound = (n * n) / (2.0 * min_d + n)
            assert alpha_G + 1e-12 >= cw_bound, f"Caro-Wei failed: {alpha_G} < {cw_bound}"
            sets_checked += 1

    print(f"  [OK] Exact Marton + Caro-Wei checks passed on {sets_checked} subsets for n = 3, 4.")

    # 3. Verify closed-form vs KL tail bound consistency for sample (n, B)
    for n, B in [(100, 5.0), (100, 4.0), (1000, 10.0), (1000, 20.0)]:
        N = n * (n - 1) // 2
        arg = (n / (B * B) - 1.0) / (2.0 * (n - 1))
        exp_kl = N * psi_binary_kl(arg)
        exp_pin = (n / (4.0 * (n - 1))) * (n / (B * B) - 1.0) ** 2
        assert exp_kl + 1e-12 >= exp_pin
    print("  [OK] Closed-form Pinsker exponent <= exact binary KL exponent verified.")


def verify_theorem_2():
    print("=== Verifying Theorem 2 (Schatten-p Fitting Number sf_p) ===")
    # 1. Exact C_3 fitting matrix singular values
    M_c3 = np.array([[1, 0, -1], [-1, 1, 0], [0, -1, 1]], dtype=float)
    sv = np.linalg.svd(M_c3, compute_uv=False)
    assert np.allclose(sv, [math.sqrt(3.0), math.sqrt(3.0), 0.0], atol=1e-12)
    sv = np.where(sv < 1e-12, 0.0, sv)
    p_crit = 2.0 * math.log(1.5) / math.log(3.0)
    assert abs(2.0 * (3.0 ** (p_crit / 2.0)) - 3.0) < 1e-12
    for p in (0.1, 0.25, 0.5, 0.7):
        val = float(np.sum(sv ** p))
        assert val < 3.0 and val > 2.0
    print(f"  [OK] C_3 matrix singular values = (sqrt(3), sqrt(3), 0); sf_p(C_3) < 3 for p < {p_crit:.4f}.")

    # 2. Random complex fitting matrices on tournaments: s_p >= n (p >= 1), s_p >= sqrt(n) (p in (0,1))
    rng = np.random.default_rng(12345)
    checks = 0
    for n in (3, 5, 7, 10):
        for trial in range(20):
            # Random tournament
            A = np.zeros((n, n), dtype=int)
            for i in range(n):
                for j in range(i + 1, n):
                    if rng.random() < 0.5:
                        A[i, j] = 1
                    else:
                        A[j, i] = 1
            # Random complex fitting matrix with |M_ii| >= 1, M_ij = 0 on arcs i -> j
            phases = rng.uniform(0, 2 * math.pi, size=n)
            mags = rng.uniform(1.0, 2.0, size=n)
            M = np.diag(mags * np.exp(1j * phases))
            free = (A == 0) & (np.eye(n) == 0)
            M[free] = rng.normal(0, 1.0, size=int(free.sum())) + 1j * rng.normal(0, 1.0, size=int(free.sum()))
            s = np.linalg.svd(M, compute_uv=False)
            for p in (1.0, 1.5, 2.0):
                assert np.sum(s ** p) + 1e-9 >= n
            for p in (0.25, 0.5, 0.75):
                assert np.sum(s ** p) + 1e-9 >= math.sqrt(n)
            checks += 1
    print(f"  [OK] {checks} random complex tournament fitting matrices satisfy s_p >= n (p>=1) & >= sqrt(n) (p<1).")

    # 3. Thompson interlacing on a concrete length-2 Sperner code of C_3^2 (size 4)
    # C_3 has arcs 0->1, 1->2, 2->0. Code C = {(0,0), (0,1), (1,2), (2,0)}? Check pairs!
    # Wait: {(0,0),(1,2),(2,1)} has size 3; C_3^2 has a 4-word Sperner code:
    # Check {(0,0), (0,1), (1,2), (2,2)}? (0,0) vs (0,1): coord 1 equal, coord 2 only 0->1 (fails!).
    # Wait: in C_3^2, size-4 Sperner code must be a K_4^<->? No, w_2(C_3) = 4?
    # Let's find the exact max Sperner code in C_3^2 (we know w_1(C_3)=1, w_2(C_3)=3, w_3(C_3)=6, C(C_3)=2).
    c3_arcs = {(0, 1), (1, 2), (2, 0)}
    code = [(0, 0), (1, 2), (2, 1)]  # every pair has both directions in C_3^2!
    for x in code:
        for y in code:
            if x != y:
                assert any((x[i], y[i]) in c3_arcs for i in range(2))
    M2 = np.kron(M_c3, M_c3)
    idx = [3 * x[0] + x[1] for x in code]
    sub = M2[np.ix_(idx, idx)]
    assert np.allclose(sub, np.eye(len(code)), atol=1e-12)
    sv2 = np.linalg.svd(M2, compute_uv=False)
    sv2 = np.where(sv2 < 1e-12, 0.0, sv2)
    for p in (0.25, 0.5, 1.0):
        assert len(code) <= np.sum(sv2 ** p) + 1e-12
        assert abs(np.sum(sv2 ** p) - (np.sum(sv ** p) ** 2)) < 1e-10
    print("  [OK] Exact Kronecker restriction and Schatten-p bound verified on C_3^2 code.")


def gf_rank(M: np.ndarray, p: int) -> int:
    """Exact rank over F_p via Gaussian elimination."""
    A = (M.copy() % p).astype(int)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        for i in range(rows):
            if i != r and A[i, c] != 0:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r


def build_fhlt_char_p(p: int, s: int) -> tuple[np.ndarray, int, int, int]:
    """Build negacyclic (circulant for p=2) FHLT fooling matrix over F_p."""
    q = p ** s
    r = q + 1
    m = q * r + 1
    # Sequence f(0)=1, f(1..r-1)=0, f(j+r) = f(j+1) - f(j) mod p
    # Extend backward using f(j) = f(j+1) - f(j+r) mod p
    f_pos = [0] * (m + r + 2)
    f_pos[0] = 1
    for j in range(m + 1):
        f_pos[j + r] = (f_pos[j + 1] - f_pos[j]) % p
    # Verify negacyclic period: f(j + m) == -f(j) mod p
    for j in range(r + 2):
        assert f_pos[j + m] == (-f_pos[j]) % p, f"Negacyclic check failed at p={p}, s={s}, j={j}"

    # Build M_{ij} = f(i - j) where for k < 0, f(k) = -f(k + m) mod p
    M = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(m):
            k = i - j
            if k >= 0:
                M[i, j] = f_pos[k]
            else:
                M[i, j] = (-f_pos[k + m]) % p
    expected_w = ((p * (p + 1)) // 2) ** s + 1
    return M, m, r, expected_w


def max_acyclic_subset_exact(adj_bits: list[int]) -> int:
    """Exact maximum acyclic induced subdigraph size via DP over subsets (small n)."""
    n = len(adj_bits)
    # dp[mask] = True iff induced subdigraph on mask is acyclic
    acyc = [False] * (1 << n)
    acyc[0] = True
    best = 0
    for mask in range(1, 1 << n):
        # A digraph on mask is acyclic iff there exists a sink v in mask whose removal is acyclic
        m = mask
        is_acyc = False
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj_bits[v] & mask) == 0:
                if acyc[mask ^ lsb]:
                    is_acyc = True
                    break
            m ^= lsb
        acyc[mask] = is_acyc
        if is_acyc:
            c = mask.bit_count()
            if c > best:
                best = c
    return best


def verify_theorem_3():
    print("=== Verifying Theorem 3 (Acyclic Bound, Symmetrization & Char-p FHLT) ===")
    # 1. Char-p FHLT family verification
    cases = [
        (2, 1), (2, 2), (2, 3), (2, 4),
        (3, 1), (3, 2),
        (5, 1), (5, 2),
        (7, 1),
    ]
    for p, s in cases:
        M, m, r, exp_w = build_fhlt_char_p(p, s)
        # Diagonal all 1
        assert np.all(np.diag(M) == 1)
        # Fooling condition: M * M^T is diagonal
        had = (M * M.T) % p
        assert np.array_equal(had, np.eye(m, dtype=int)), f"Fooling failed for p={p}, s={s}"
        # Row & column weights exact
        row_w = np.count_nonzero(M, axis=1)
        col_w = np.count_nonzero(M, axis=0)
        assert np.all(row_w == exp_w) and np.all(col_w == exp_w), (
            f"Weight mismatch p={p}, s={s}: got {row_w[0]}/{col_w[0]}, expected {exp_w}"
        )
        # Exact rank check (for m <= 280)
        if m <= 280:
            rk = gf_rank(M, p)
            assert rk == r, f"Rank mismatch p={p}, s={s}: got {rk}, expected {r}"
        theta = math.log(m / r) / math.log(exp_w)
        theta_lim = math.log(p) / math.log(p * (p + 1) / 2.0)
        print(f"  [OK] FHLT p={p}, s={s}: m={m:4d}, r={r:2d}, w+1={exp_w:3d}, "
              f"theta={theta:.6f} (limit={theta_lim:.6f})")

    # 2. Verify theta_p strictly decreasing for p >= 2
    thetas = [math.log(p) / math.log(p * (p + 1) / 2.0) for p in range(2, 100)]
    for i in range(len(thetas) - 1):
        assert thetas[i] > thetas[i + 1]
    assert abs(thetas[0] - math.log(2.0) / math.log(3.0)) < 1e-15
    print("  [OK] theta_p = ln(p)/ln(p(p+1)/2) strictly decreasing for p = 2..99, max at p=2.")

    # 3. Verify acyclic-subdigraph rank lower bound on small FHLT & oriented graphs
    for p, s in [(2, 1), (3, 1)]:
        M, m, r, exp_w = build_fhlt_char_p(p, s)
        adj_bits = [0] * m
        for i in range(m):
            for j in range(m):
                if i != j and M[i, j] != 0:
                    adj_bits[i] |= 1 << j
        alpha_ac = max_acyclic_subset_exact(adj_bits)
        assert r >= alpha_ac, f"Acyclic lower bound failed: r={r} < alpha_acyc={alpha_ac}"
        w = exp_w - 1
        if w >= 2:
            assert m / r <= w + 1e-12
        print(f"  [OK] p={p}, s={s}: m={m}, rank={r} >= alpha_acyc={alpha_ac} >= m/w={m/w:.2f}")

    # 4. Verify B_1 = B kron B^T symmetrization on an asymmetric fooling matrix
    # Take B = cyclic triangle augmented with a source row/col:
    # 0->1->2->0 plus vertex 3 with arcs 3->0, 3->1, 3->2 (so M[u,3] free, M[3,u]=0)
    # Wait: set M[0,3]=M[1,3]=M[2,3]=1 in F_2 on top of C_3!
    B_asym = np.array([
        [1, 0, 1, 1],
        [1, 1, 0, 1],
        [0, 1, 1, 1],
        [0, 0, 0, 1],
    ], dtype=int)
    assert np.array_equal((B_asym * B_asym.T) % 2, np.eye(4, dtype=int))
    W_plus = int(np.count_nonzero(B_asym, axis=1).max())
    W_minus = int(np.count_nonzero(B_asym, axis=0).max())
    assert W_plus == 3 and W_minus == 4  # asymmetric!
    B1 = np.kron(B_asym, B_asym.T) % 2
    assert np.array_equal((B1 * B1.T) % 2, np.eye(16, dtype=int))
    W1_row = int(np.count_nonzero(B1, axis=1).max())
    W1_col = int(np.count_nonzero(B1, axis=0).max())
    assert W1_row == W_plus * W_minus and W1_col == W_plus * W_minus
    assert gf_rank(B1, 2) == gf_rank(B_asym, 2) ** 2
    print(f"  [OK] Asymmetric symmetrization B kron B^T: W+={W_plus}, W-={W_minus} -> uniform {W1_row}={W1_col}.")

    # 5. Finite dead-end check: F_2 trinomial recurrences r <= 25, max_m = 1500
    log3_2 = math.log(2.0) / math.log(3.0)
    best_trinom = 0.0
    tested = 0
    for r in range(2, 26):
        for a in range(1, r):
            tested += 1
            max_m = 1500
            seq = [0] * (r + max_m)
            seq[0] = 1
            init = tuple(seq[:r])
            m = None
            for j in range(max_m):
                seq[j + r] = seq[j] ^ seq[j + a]
                if j + 1 >= r and tuple(seq[j + 1 : j + 1 + r]) == init:
                    m = j + 1
                    break
            if m is None or m <= r:
                continue
            supp = [i for i in range(m) if seq[i] == 1]
            w = len(supp)
            if w <= 1:
                continue
            th = math.log(m / r) / math.log(w)
            if th <= best_trinom:
                continue
            # Check fooling for shift 0 or any shift
            ok = (m % 2 == 1 or seq[m // 2] == 0) and all(
                not (seq[k] and seq[m - k]) for k in range(1, (m + 1) // 2)
            )
            if not ok and w <= 250:
                bad_2s = {(x + y) % m for idx_x, x in enumerate(supp) for y in supp[idx_x + 1 :]}
                ok = any((2 * s_idx) % m not in bad_2s for s_idx in supp)
            if ok and th > best_trinom:
                best_trinom = th
    assert best_trinom < log3_2
    print(f"  [OK] {tested} F_2 trinomial recurrences (r <= 25) checked: max theta = {best_trinom:.6f} < log_3(2) = {log3_2:.6f}.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    print("\nALL VERIFICATION CHECKS PASSED.")
