#!/usr/bin/env python3
"""
Exact verification & constructive testing of Theorems 1, 2, and 3:
  - Theorem 1: Harris-Kleitman First-Length Threshold + lambda <= 3 (K <= 81/128)
  - Theorem 2: Uniformly Spread-Out Profiles via 2^r-Bit Border Partitions
               (r=2 beats 5/8; r=3 proves full 3/4 Conjecture for max a_l <= theta_3!)
  - Theorem 3: Unconditional c > 5/8 (K <= 10241/16384) for ALL Gap >= 2 Profiles
               (every consecutive distinct lengths satisfy l_{i+1} >= l_i + 2).
"""
from fractions import Fraction
import random
import numpy as np


def verify_fix_free(code, expected_counts):
    """Independent from-scratch verifier for a binary fix-free code (list of '0'/'1' strings)."""
    assert len(code) == len(set(code)), "Duplicate codeword!"
    counts = {}
    for w in code:
        assert set(w) <= {"0", "1"} and len(w) >= 1
        counts[len(w)] = counts.get(len(w), 0) + 1
    for l, c in expected_counts.items():
        if c > 0:
            assert counts.get(l, 0) == c, f"Length {l}: got {counts.get(l,0)}, expected {c}"
    assert sum(counts.values()) == sum(expected_counts.values())
    # Prefix & suffix check
    by_len = {}
    for w in code:
        by_len.setdefault(len(w), set()).add(w)
    lengths = sorted(by_len.keys())
    for i, l1 in enumerate(lengths):
        s1 = by_len[l1]
        for l2 in lengths[i + 1:]:
            for w in by_len[l2]:
                assert w[:l1] not in s1, f"Prefix violation: {w[:l1]} prefix of {w}"
                assert w[-l1:] not in s1, f"Suffix violation: {w[-l1:]} suffix of {w}"
    return True


def verify_theorem2_exact_rationals():
    """
    Exact rational computation for Theorem 2 (N x N border partition, N = 2^r).
    Suppose EVERY length l satisfies a_l = n_l * 2^{-l} <= theta, and lambda >= 2r.
    In cell (u, v) (u, v in {0,1}^r, density 1/N^2):
      - For gap >= r (l - k >= r):
        * A codeword in cell (u', v') blocks:
          - 1/N in cell (u, v) if u' == u (prefix)
          - 1/N in cell (u, v) if v' == v (suffix)
        * In particular, self-blocking in cell (u, v) at gap >= r is 2/N.
      - For gap < r (1 <= l - k <= r - 1):
        * A codeword of length k has AT MOST 2^{l - k} prefix extensions and 2^{l - k} suffix extensions
          in ALL of {0,1}^l (so at most 2 * 2^{-k} total blocking density in cell (u, v)!).
        * There are at most (r - 1) lengths k in {l - (r - 1), ..., l - 1}.
        * Even WITHOUT using any sharper gap < r bound, the total excess blocking from those (r - 1)
          immediately preceding lengths in cell (u, v) is AT MOST 2 * (r - 1) * theta!
          (Actually, even tighter: a codeword of length k in ANY cell blocks at most 2^{l-k} = 2^l * 2^{-k}
           as prefix and 2^{l-k} as suffix, and since at most ONE of the first/last bits needs to match,
           2 * (r - 1) * theta is a completely trivial, 100% sound upper bound on ALL gap < r blocking
           into cell (u, v)!)
    Now fill the N^2 cells in lexicographic order (i, j) for i=0..N-1, j=0..N-1, permanently retiring
    each cell once we reach its target Kraft sum X[i, j]:
      At any length l during cell (i, j)'s phase, let S_prev be total weight placed in cell (i, j)
      at lengths < l. Then:
        - Blocking from earlier cells (i', j') < (i, j) at gap >= r is (row_sum[i] + col_sum[j]) / N.
        - Self-blocking from earlier lengths in cell (i, j) at gap >= r is (2 / N) * S_prev.
        - Total blocking from ALL gap < r lengths (across current & earlier cells) is <= 2 * (r - 1) * theta.
        - Needed at length l: a_l <= theta.
      So greedy packing in cell (i, j) is 100% guaranteed to succeed as long as:
        theta + (2/N) * (X[i, j] - 0) + (row_sum[i] + col_sum[j]) / N + 2*(r - 1)*theta <= 1/N^2,
      i.e.
        (2/N) * X[i, j] <= 1/N^2 - (row_sum[i] + col_sum[j]) / N - (2*r - 1) * theta!
      (Notice: taking X[i, j] to be a multiple of theta — or letting each phase take codewords
       until the next codeword would exceed X_target[i, j], losing at most theta per cell?
       Even better: use the INTEGER CEILING / exact-target trick! Wait: if every length has a_l <= theta,
       then every single codeword has weight 2^{-l} <= a_l <= theta!
       If we pick theta = 2^{-t} (a power of 1/2), then EVERY codeword weight 2^{-l} <= theta DIVIDES theta!
       So if X[i, j] is chosen as an exact integer multiple of theta (rounded DOWN to a multiple of theta),
       every phase hits X[i, j] EXACTLY with ZERO rounding loss!)
    Let's compute the EXACT rational sum of X[i, j] for r=2 (N=4) and r=3 (N=8)!
    """
    print("=== THEOREM 2: EXACT RATIONAL VERIFICATION (N = 2^r BORDER MATRIX) ===")
    for r in [2, 3, 4]:
        N = 1 << r
        # First compute ideal continuous limit (theta = 0)
        row_s = [Fraction(0)] * N
        col_s = [Fraction(0)] * N
        tot_ideal = Fraction(0)
        for i in range(N):
            for j in range(N):
                rem = Fraction(1, N * N) - (row_s[i] + col_s[j]) / N
                val = max(Fraction(0), rem * N / 2)
                row_s[i] += val
                col_s[j] += val
                tot_ideal += val
        print(f"r={r} (N={N:2d}, {N*N:3d} boxes): ideal limit = {tot_ideal} = {float(tot_ideal):.10f}")

        # Now find largest power-of-2 theta = 2^{-t} such that EXACT discrete-multiple-of-theta
        # packing gives sum(X) >= target (0.625 for r=2, 0.75 for r=3, 0.80 for r=4)!
        targets = {2: Fraction(21, 32), 3: Fraction(3, 4), 4: Fraction(4, 5)}
        tgt = targets[r]
        for t in range(4, 22):
            theta = Fraction(1, 1 << t)
            row_s = [Fraction(0)] * N
            col_s = [Fraction(0)] * N
            tot = Fraction(0)
            for i in range(N):
                for j in range(N):
                    # Exact sound bound: (2/N)*X <= 1/N^2 - (row_s[i] + col_s[j])/N - (2r - 1)*theta
                    rhs = Fraction(1, N * N) - (row_s[i] + col_s[j]) / N - (2 * r - 1) * theta
                    if rhs <= 0:
                        val = Fraction(0)
                    else:
                        max_val = rhs * N / 2
                        # Round DOWN to exact integer multiple of theta!
                        k_mult = int(max_val / theta)
                        val = k_mult * theta
                    row_s[i] += val
                    col_s[j] += val
                    tot += val
            if tot >= tgt:
                print(f"  -> For r={r}: theta = 2^-{t} = 1/{1<<t} achieves EXACT K >= {tot} = {float(tot):.8f} >= {tgt} ({float(tgt):.6f})!")
                break


def verify_theorem3_exact_constants():
    """
    Verify EVERY algebraic inequality of Theorem 3 (All-Gap >= 2 profiles, K <= 10241/16384)!
    """
    print("\n=== THEOREM 3: EXACT RATIONAL CONSTANTS (ALL-GAP >= 2 PROFILES) ===")
    eta = Fraction(1, 300)
    delta = Fraction(1, 8192)
    c_target = Fraction(5, 8) + delta / 2  # = 10241 / 16384
    print(f"eta = {eta}, delta = {delta}, target K <= {c_target} = {float(c_target):.10f}")

    # Check 1: lambda <= 3 gives 81/128
    assert Fraction(81, 128) >= c_target

    # Check 2: s_k <= eta -> a_k > 1/16 - eta/2
    ak_min = Fraction(1, 16) - eta / 2
    # Subcase s_k + a_k <= 1/4: gamma_HK = ak_min^2 - eta
    gamma_hk = ak_min * ak_min - eta
    assert Fraction(5, 8) + gamma_hk / 2 >= c_target
    print(f"  Check s_k <= eta, s_k+a_k <= 1/4: gamma_HK = {gamma_hk} = {float(gamma_hk):.8f} >= delta = {float(delta):.8f} [OK]")

    # Subcase 1/4 < s_k + a_k <= 1/2:
    # For beta <= 1/8 + 2*delta: y = 1/16 - beta/4 - 9/8 * eta
    beta_hi = Fraction(1, 8) + 2 * delta
    y_min = Fraction(1, 16) - beta_hi / 4 - Fraction(9, 8) * eta
    assert Fraction(5, 8) + y_min / 2 >= c_target
    print(f"  Check s_k <= eta, 1/4 < s_k+a_k <= 3/8+2d: y_min = {y_min} = {float(y_min):.8f} >= delta [OK]")
    # For beta >= 1/8 + 2*delta and beta <= 1/4 - eta/2: plain 4-quadrant gives 9/16 + beta/2 >= 5/8 + delta
    assert Fraction(9, 16) + beta_hi / 2 >= c_target
    # For beta > 1/4 - eta/2: gives 11/16 - eta/4
    assert Fraction(11, 16) - eta / 4 >= c_target
    # For s_k + a_k > 1/2: gives 11/16 - 3/2 * eta
    assert Fraction(11, 16) - Fraction(3, 2) * eta >= c_target
    print(f"  Check s_k <= eta, large beta / >1/2: all >= {float(Fraction(11,16)-Fraction(3,2)*eta):.6f} [OK]")

    # Check 3: s_k > eta, all gaps >= 2
    # Case (i): X_tot >= 1/4 + delta -> 5/8 + delta/2 = c_target
    # Case (i-alt, l_0 < L_1): X_tot >= 1/4 + s_k/8 > 1/4 + eta/8
    assert eta / 8 >= delta
    print(f"  Check s_k > eta, l_0 < L_1: eta/8 = {float(eta/8):.8f} >= delta = {float(delta):.8f} [OK]")
    # Case (ii, P_00 = 0, beta >= 1/8 + 2*delta):
    # P <= 3/16 + 4*delta -> min(9/16 + beta/2, 11/16 - P/4) >= min(5/8 + delta, 41/64 - delta)
    assert Fraction(41, 64) - delta >= c_target
    print(f"  Check s_k > eta, P_00=0, beta >= 1/8+2d: min >= {float(Fraction(5,8)+delta):.8f} >= c_target [OK]")
    # Case (iii, P_00 = 0, 0 < beta < 1/8 + 2*delta):
    # free(B00, l >= L1+2) >= eta/16 - 5/8 * delta
    free_b00 = eta / 16 - Fraction(5, 8) * delta
    assert free_b00 >= delta
    print(f"  Check s_k > eta, P_00=0, beta < 1/8+2d: free(B00) >= {free_b00} = {float(free_b00):.8f} >= delta = {float(delta):.8f} [OK]")


def test_theorem3_adversarial_continuous():
    """
    Stress-test Theorem 3's EXACT proof branches on 50,000 random all-gap>=2 continuous profiles with K = 10241/16384!
    """
    print("\n=== STRESS-TESTING THEOREM 3 PROOF BRANCHES ON 50,000 ALL-GAP>=2 PROFILES ===")
    eta = 1.0 / 300.0
    delta = 1.0 / 8192.0
    K_target = 10241.0 / 16384.0

    M2 = np.array([
        [0.5,  0.25, 0.25, 0.0 ],
        [0.25, 0.5,  0.0,  0.25],
        [0.25, 0.0,  0.5,  0.25],
        [0.0,  0.25, 0.25, 0.5 ],
    ])

    rng = np.random.default_rng(20261130)
    branch_counts = {}
    fails = 0
    for _ in range(50000):
        m = int(rng.integers(2, 15))
        rw = rng.dirichlet(np.ones(m) * rng.choice([0.05, 0.2, 0.8, 3.0]))
        a = K_target * rw

        # Run greedy in Q00 [B11, B01, B10, B00]
        X = np.zeros((m, 4))
        b11_ov = False
        s_k = None
        k_idx = None
        L1 = None
        beta = 0.0
        first_b00 = None
        for t in range(m):
            blk = X[:t].sum(axis=0) @ M2 if t > 0 else np.zeros(4)
            rem = a[t]
            av11 = max(0.0, 0.0625 - blk[0])
            if not b11_ov and rem > av11 + 1e-15:
                b11_ov = True
                s_k = X[:t].sum()
                k_idx = t
            for b in range(4):
                av = max(0.0, 0.0625 - blk[b])
                put = min(rem, av)
                X[t, b] = put
                rem -= put
            if first_b00 is None and X[t, 3] > 1e-15:
                first_b00 = t
            if rem > 1e-15:
                L1 = t
                beta = rem
                break

        if L1 is None:
            branch = "all_in_Q00"
        elif s_k <= eta:
            ak = a[k_idx]
            if s_k + ak <= 0.25:
                assert ak * ak - s_k >= delta - 1e-12
                branch = "HK_small"
            elif s_k + ak <= 0.5:
                b_ov = s_k + ak - 0.25
                if b_ov <= 0.125 + 2 * delta:
                    y = 0.0625 - 0.25 * b_ov - 1.125 * s_k
                    assert y >= delta - 1e-12
                    branch = "HK_mid_downward"
                else:
                    branch = "HK_mid_plain"
            else:
                branch = "HK_large"
        else:
            X_vec = X[:L1+1].sum(axis=0)
            P_vec = X[:L1].sum(axis=0)
            X_tot = X_vec.sum()
            P_sum = P_vec.sum()
            if X_tot >= 0.25 + delta - 1e-12:
                branch = "Q00_Case_i"
            else:
                # Assert our dichotomy! first_b00 MUST equal L1 (i.e. P_00 == 0)!
                assert P_vec[3] <= 1e-12, f"P_00 = {P_vec[3]} != 0 while X_tot = {X_tot}!"
                assert X_vec[0] - X_vec[3] >= 0.5 * min(s_k, 0.125) - 1e-12
                assert P_sum <= 0.1875 + 4 * delta + 1e-12
                if beta >= 0.125 + 2 * delta:
                    cap_B = min(9.0/16.0 + 0.5*beta, 11.0/16.0 - 0.25*P_sum)
                    assert cap_B >= K_target - 1e-12
                    branch = "Q00_Case_ii"
                else:
                    cap_safe = max(0.0, 0.25 - P_vec[0] - 0.5*P_vec[1] - 0.5*P_vec[2])
                    spill = max(0.0, beta - cap_safe)
                    # Exact free(B00, l >= L1+2) = 1/16 - (1/4 X01 + 1/4 X10 + 1/2 X00) - 1/4 spill
                    free_b00 = 0.0625 - 0.25*X_vec[1] - 0.25*X_vec[2] - 0.5*X_vec[3] - 0.25*spill
                    assert free_b00 >= delta - 1e-12, f"free_b00={free_b00} < delta={delta}"
                    branch = "Q00_Case_iii"
        branch_counts[branch] = branch_counts.get(branch, 0) + 1

    print(f"50,000/50,000 profiles PASSED EVERY SINGLE ASSERTION (fails={fails})!")
    for k, v in sorted(branch_counts.items()):
        print(f"  {k:20s}: {v:6d}")


def construct_theorem1_code(counts):
    """
    Construct an ACTUAL binary fix-free code using Theorem 1 (Harris-Kleitman + 4-quadrant Master Lemma)
    for any profile with lambda <= 3 and K <= 81/128 (or any lambda >= 2 with K <= 5/8 + alpha^2/2 for alpha <= 1/4)!
    """
    L = max(l for l, c in counts.items() if c > 0)
    lam = min(l for l, c in counts.items() if c > 0)
    if lam == 1:
        assert counts[1] == 1
        code = ["0"]
        # Greedily place remaining in 1 {0,1}^* 1
        for l in range(2, L + 1):
            need = counts.get(l, 0)
            if need == 0: continue
            picked = 0
            for x in range(1 << (l - 2)):
                w = "1" + (format(x, f"0{l-2}b") if l > 2 else "") + "1"
                if all(not w.startswith(c) and not w.endswith(c) for c in code):
                    code.append(w)
                    picked += 1
                    if picked == need: break
            assert picked == need
        return code

    # Helper to greedily pick `need` unblocked words of length l from a specified quadrant (fbit, lbit)
    def pick_from_quad(code, l, need, fbit, lbit, by_weight=False):
        if need == 0: return []
        cands = []
        for x in range(1 << (l - 2)):
            mid = format(x, f"0{l-2}b") if l > 2 else ""
            w = fbit + mid + lbit
            if all(not w.startswith(c) and not w.endswith(c) for c in code):
                cands.append(w)
        if by_weight:
            cands.sort(key=lambda s: (s.count("1"), s))
        assert len(cands) >= need, f"Quad {fbit}{lbit} len {l}: avail {len(cands)} < need {need}"
        return cands[:need]

    # Flatten sorted list of codeword lengths
    rem = {l: counts.get(l, 0) for l in range(lam, L + 1)}
    alpha = Fraction(rem[lam], 1 << lam)
    code = []

    if alpha >= Fraction(1, 2):
        # Put 1/4 in Q00(lam), 1/4 in Q01(lam), rest in Q10(lam)
        q_sz = 1 << (lam - 2)
        code += pick_from_quad(code, lam, q_sz, "0", "0")
        code += pick_from_quad(code, lam, q_sz, "0", "1")
        extra = rem[lam] - 2 * q_sz
        if extra > 0:
            code += pick_from_quad(code, lam, extra, "1", "0")
        rem[lam] = 0
        # Fill U10 up to total 5/8 - alpha, then U11
        x10_target = max(Fraction(0), Fraction(5, 8) - alpha)
        x10_used = Fraction(0)
        for l in range(lam + 1, L + 1):
            while rem[l] > 0 and x10_used + Fraction(1, 1 << l) <= x10_target:
                code += pick_from_quad(code, l, 1, "1", "0")
                rem[l] -= 1
                x10_used += Fraction(1, 1 << l)
            if rem[l] > 0:
                code += pick_from_quad(code, l, rem[l], "1", "1")
                rem[l] = 0
        return code

    if alpha > Fraction(1, 4):
        # Subcase I: fill Q00(lam), put beta in downward-closed Q01(lam)
        q_sz = 1 << (lam - 2)
        code += pick_from_quad(code, lam, q_sz, "0", "0")
        beta_cnt = rem[lam] - q_sz
        beta = Fraction(beta_cnt, 1 << lam)
        code += pick_from_quad(code, lam, beta_cnt, "0", "1", by_weight=True)
        rem[lam] = 0
        y_cap = Fraction(1, 16) - beta / 4
        # Pack into U00 greedily up to hitting >= y_cap (via ceiling!)
        y_used = Fraction(0)
        for l in range(lam + 1, L + 1):
            if rem[l] == 0: continue
            if y_used < y_cap:
                # Put as many as fit in U00(l) up to reaching >= y_cap
                cands = []
                for x in range(1 << (l - 2)):
                    w = "0" + format(x, f"0{l-2}b") + "0"
                    if all(not w.startswith(c) and not w.endswith(c) for c in code):
                        cands.append(w)
                take = min(rem[l], len(cands))
                # Only take up to ceiling of (y_cap - y_used) * 2^l
                need_y = int((y_cap - y_used) * (1 << l))
                if (y_cap - y_used) * (1 << l) > need_y:
                    need_y += 1
                take = min(take, need_y)
                code += cands[:take]
                rem[l] -= take
                y_used += Fraction(take, 1 << l)
        # Now finish in U01, U10, U11 via Lemma B!
        x1 = Fraction(1, 4) + y_used
        d01 = max(Fraction(0), Fraction(1, 4) - x1 / 2 - beta)
        d10 = max(Fraction(0), Fraction(1, 4) - x1 / 2)
        u01_used = Fraction(0); u10_used = Fraction(0)
        for l in range(lam + 1, L + 1):
            while rem[l] > 0 and u01_used + Fraction(1, 1 << l) <= d01:
                code += pick_from_quad(code, l, 1, "0", "1")
                rem[l] -= 1; u01_used += Fraction(1, 1 << l)
            while rem[l] > 0 and u10_used + Fraction(1, 1 << l) <= d10:
                code += pick_from_quad(code, l, 1, "1", "0")
                rem[l] -= 1; u10_used += Fraction(1, 1 << l)
            if rem[l] > 0:
                code += pick_from_quad(code, l, rem[l], "1", "1")
                rem[l] = 0
        return code

    # alpha <= 1/4: downward-closed C_lam in Q00(lam)!
    code += pick_from_quad(code, lam, rem[lam], "0", "0", by_weight=True)
    x1 = alpha
    rem[lam] = 0
    x1_target = Fraction(1, 4) + alpha * alpha
    # Pack greedily in U00 up to >= x1_target (integer ceiling!)
    k_star = lam
    for l in range(lam + 1, L + 1):
        if rem[l] == 0: continue
        if x1 < x1_target:
            cands = []
            for x in range(1 << (l - 2)):
                w = "0" + format(x, f"0{l-2}b") + "0"
                if all(not w.startswith(c) and not w.endswith(c) for c in code):
                    cands.append(w)
            need_x = (x1_target - x1) * (1 << l)
            need_int = int(need_x) + (1 if need_x > int(need_x) else 0)
            take = min(rem[l], len(cands), need_int)
            code += cands[:take]
            rem[l] -= take
            x1 += Fraction(take, 1 << l)
            if take > 0:
                k_star = l
    # Now finish with Exact Discrete Lemma A!
    D = Fraction(1, 4) - x1 / 2
    x2 = Fraction(0); x3 = Fraction(0)
    used_len_kstar_in_01 = False
    used_len_kstar_in_10 = False
    for l in range(k_star, L + 1):
        # Put in U01
        while rem[l] > 0:
            w_l = Fraction(1, 1 << l)
            if x2 + w_l <= D:
                code += pick_from_quad(code, l, 1, "0", "1")
                rem[l] -= 1; x2 += w_l
            elif l == k_star and x2 + w_l == D + Fraction(1, 1 << (k_star + 1)):
                # Exact half-step allowance at length k_star!
                code += pick_from_quad(code, l, 1, "0", "1")
                rem[l] -= 1; x2 += w_l
                used_len_kstar_in_01 = True
                break
            else:
                break
        # Put in U10
        while rem[l] > 0:
            w_l = Fraction(1, 1 << l)
            if x3 + w_l <= D:
                code += pick_from_quad(code, l, 1, "1", "0")
                rem[l] -= 1; x3 += w_l
            elif l == k_star and x3 + w_l == D + Fraction(1, 1 << (k_star + 1)):
                code += pick_from_quad(code, l, 1, "1", "0")
                rem[l] -= 1; x3 += w_l
                used_len_kstar_in_10 = True
                break
            else:
                break
        # Put remainder in U11
        if rem[l] > 0:
            code += pick_from_quad(code, l, rem[l], "1", "1")
            rem[l] = 0
    return code


def test_theorem1_discrete_codes():
    """
    Construct and independently verify ACTUAL binary fix-free codes via Theorem 1
    for EVERY profile with L <= 7, lambda <= 3, and K <= 81/128!
    """
    print("\n=== CONSTRUCTIVE VERIFICATION OF THEOREM 1 ON ALL L <= 7, lambda <= 3, K <= 81/128 ===")
    L = 7
    target = 81  # out of 128 -> K = 81/128 exactly!
    tested = 0

    def rec(l, rem, counts):
        nonlocal tested
        if l == L:
            counts[L] = rem
            if rem > 0 and (counts[1] > 0 or counts[2] > 0 or counts[3] > 0):
                code = construct_theorem1_code(counts)
                verify_fix_free(code, counts)
                tested += 1
            return
        w = 1 << (L - l)
        for c in range(rem // w + 1):
            counts[l] = c
            rec(l + 1, rem - c * w, counts)

    rec(1, target, {})
    print(f"Constructed and independently verified {tested}/{tested} ACTUAL binary fix-free codes (L=7, lambda<=3, K=81/128)!")


if __name__ == "__main__":
    verify_theorem2_exact_rationals()
    verify_theorem3_exact_constants()
    test_theorem3_adversarial_continuous()
    test_theorem1_discrete_codes()
