"""Exact rational verification and exhaustive string-level audit for the
unrestricted binary fix-free Kraft threshold:

    K <= 5/8 + 9 * 2^{-21} = 1310729 / 2097152  (72x larger gain above 5/8 than 5/8 + 2^{-24})

via a 3-box bifix-free border partition (B0 = 0111...1110, B1 = 0111...S1, B2 = P2...1110)
with downward-closed reserved box Bres = 000...000 and symmetric Q01/Q10 overflow splitting.
"""

from fractions import Fraction as Q


def in_S1(s: str) -> bool:
    """Length >= 4 string whose suffix ends in 0, does not end in 000, and does not end in 1110."""
    return s.endswith("0") and (not s.endswith("000")) and (not s.endswith("1110"))


def in_P2(s: str) -> bool:
    """Bit-reversal of in_S1: starts with 0, does not start with 000, does not start with 0111."""
    return s.startswith("0") and (not s.startswith("000")) and (not s.startswith("0111"))


def box_words(box: str, n: int):
    out = []
    for x in range(1 << n):
        s = format(x, f"0{n}b")
        if box == "B0" and s.startswith("0111") and s.endswith("1110"):
            out.append(s)
        elif box == "B1" and s.startswith("0111") and in_S1(s):
            out.append(s)
        elif box == "B2" and in_P2(s) and s.endswith("1110"):
            out.append(s)
        elif box == "Bres" and s.startswith("000") and s.endswith("000"):
            out.append(s)
    return out


def verify_exact_rational_inequalities():
    print("=== PART 1: EXACT RATIONAL INEQUALITIES ===")
    theta = Q(3, 1024)       # strict light cutoff: light <=> a_l < theta; heavy <=> a_l >= theta
    tau = Q(1, 512)          # dyadic unit: a_l < 3/1024 < 1/256 => l >= 9 => 2^{-l} divides 1/512
    g = theta * theta        # 9 / 1048576 = 9 * 2^{-20}
    P = Q(1, 4) + g          # target Q00 weight
    K_max = Q(5, 8) + g / 2  # 5/8 + 9 * 2^{-21} = 1310729 / 2097152

    X0 = Q(5, 512)           # quota in B0 (density 1/256)
    X1 = Q(15, 512)          # quota in B1 (density 5/256)
    X2 = Q(15, 512)          # quota in B2 (density 5/256)
    p_tot = X0 + X1 + X2     # 35 / 512

    # Basic parameter checks
    assert g == Q(9, 2**20)
    assert K_max == Q(5, 8) + Q(9, 2**21) == Q(1310729, 2097152)
    assert (K_max - Q(5, 8)) / Q(1, 2**24) == 72
    assert theta < Q(1, 256)             # ensures every light level has l >= 9, so 2^{-l} | tau = 1/512
    assert X0 % tau == 0 and X1 % tau == 0 and X2 % tau == 0
    assert X1 >= 4 * theta and X2 >= 4 * theta   # ensures levels m0, m0-1, m0-2, m0-3 cannot lie in B0
    assert p_tot == Q(35, 512)

    # Phase 1 (B0 = 0111...1110, density 1/256):
    #   Gap 1,2,3: 0 self-blocking; Gap >= 4: 1/8 self-blocking.
    #   Blocking + current demand <= (1/8)*(X0 - a_l) + a_l = (1/8)*X0 + (7/8)*a_l < (1/8)*X0 + (7/8)*theta.
    assert Q(1, 8) * X0 + Q(7, 8) * theta <= Q(1, 256)
    print(f"  Phase 1 slack in B0:  1/256 - ((1/8)X0 + (7/8)theta) = {Q(1, 256) - (Q(1, 8)*X0 + Q(7, 8)*theta)}")

    # Phase 2 (B1 = 0111...S1, density 5/256):
    #   B0 -> B1: gap>=4 is 5/16; gap=3 is 3/8 (+1/16); gap=2 is 1/4 (-1/16); gap=1 is 1/2 (+3/16).
    #   B1 -> B1: gap>=4 is 3/8;  gap=3 is 3/8 (0);     gap=2 is 1/4 (-1/8);  gap=1 is <=1/2 (+1/8).
    #   Wait: at gap 1, total excess from level l-1 (split between B0 and B1) is <= (3/16)*a_{l-1}.
    #   At gap 2, excess is <= 0.
    #   At gap 3, excess is <= (1/16)*a_{l-3}.
    #   Current level demand a'_l minus (3/8)*a'_l is (5/8)*a'_l.
    #   Total: (5/16)*X0 + (3/8)*X1 + (3/16 + 1/16 + 5/8)*theta = (5/16)*X0 + (3/8)*X1 + (7/8)*theta <= 5/256!
    phase2_lhs = Q(5, 16) * X0 + Q(3, 8) * X1 + Q(7, 8) * theta
    assert phase2_lhs <= Q(5, 256)
    print(f"  Phase 2 slack in B1:  5/256 - ((5/16)X0 + (3/8)X1 + (7/8)theta) = {Q(5, 256) - phase2_lhs}")
    # Phase 3 (B2 = P2...1110, density 5/256) is symmetric with zero interaction with B1.

    # Overcount in B0 (density 1/256) at EVERY l >= m0 after Phases 1-3 complete:
    #   Since X1 + X2 = 30/512 = 60/1024 > 4*theta = 12/1024, no word of B0 can have length in {m0-3, m0-2, m0-1, m0}.
    #   Therefore EVERY word of B0 has length <= m0 - 4 <= l - 4 (gap >= 4), contributing FULL 1/8 to B0(l)!
    #   Words of B1 and B2 with gap >= 4 contribute FULL 1/16 to B0(l).
    #   Only the at most 4 levels {l, l-1, l-2, l-3} (all in B1 U B2, each with weight < theta) can miss their 1/16
    #   contribution, losing at most 4 * (1/16) * theta = (1/4) * theta!
    overcount_lo = Q(1, 8) * X0 + Q(1, 16) * (X1 + X2) - Q(1, 4) * theta - Q(1, 256)
    assert overcount_lo > g
    print(f"  Overcount in B0:      >= {overcount_lo} ({float(overcount_lo):.6e}) > g = {g} ({float(g):.6e})  (ratio {float(overcount_lo/g):.1f}x)")

    # Heavy level k <= 8: C_light is empty (p = 0), and a_k >= 2^{-k} >= 1/256 > theta.
    assert Q(1, 256) > theta
    assert Q(1, 256) ** 2 > g
    #   If k <= 8 and a_k > 1/4 with 0 < beta < 1/8 + 2*g:
    #     For k = 2, a_2 > 1/4 => n_2 >= 2 => beta >= 1/4 > 1/8 + 2*g (never enters small-beta branch).
    #     For 3 <= k <= 8, putting beta in downward-closed B* subset Q01(k) leaves upward-closed S of
    #     density 1/4 - beta > 1/8 - 2*g, giving Harris-Kleitman free density >= (1/4)*mu(S) > 1/32 - g/2 > g.
    assert Q(1, 32) - g / 2 > g

    # Heavy level k >= 9, Subcase 4a (a_k <= t):
    #   Bres(k) = 000{0,1}^{k-6}000 has density 1/64 and is completely untouched by B0 U B1 U B2.
    #   Seed size = ceil(theta * 2^k); since k >= 9, seed density d = ceil(theta * 2^k) / 2^k < theta + 2^{-9} = 5/1024 < 1/64!
    assert theta + tau < Q(1, 64)
    #   Seed is downward-closed in Q00(k) with d >= theta => Harris-Kleitman overlap >= d^2 >= theta^2 = g!

    # Heavy level k >= 9, Subcase 4b (a_k > t, x = p + t in [1/4, 1/4 + g)):
    #   Branch 1: beta >= 1/8 + 2*g.
    #     Free capacity in each of Q01(k), Q10(k) is 1/4 - p/2 > 1/4 - p_tot/2.
    assert Q(1, 4) - p_tot / 2 > Q(1, 8) + 2 * g
    #     Combined free capacity of Q01(k) and Q10(k) exceeds K_max - 1/4 = 3/8 + g/2:
    assert 2 * (Q(1, 4) - p_tot / 2) > K_max - Q(1, 4)
    #     Completion formula (1) with b1 >= 1/8 + 2*g and x >= 1/4:
    assert Q(3, 8) + Q(3, 4) * Q(1, 4) + Q(1, 2) * (Q(1, 8) + 2 * g) >= K_max

    #   Branch 2: 0 < beta < 1/8 + 2*g (symmetric split b1 + b2 = beta, |b1 - b2| <= 2^{-k} <= tau).
    #     Check both b1, b2 fit in Q01(k), Q10(k):
    b_max = (Q(1, 8) + 2 * g + tau) / 2
    assert b_max < Q(1, 4) - p_tot / 2
    #     Guaranteed free density in Q00(l) for ALL l > k:
    #       F(r1, r2) >= F(0, 0) = (1/4 - beta/2)^2 - (b1 - b2)^2 / 4 - p/2
    #                 > (3/16 - g)^2 - tau^2 / 4 - p_tot / 2
    free_4b_lo = (Q(3, 16) - g) ** 2 - (tau ** 2) / 4 - p_tot / 2
    assert free_4b_lo > g
    print(f"  Subcase 4b free in Q00: > {float(free_4b_lo):.6e} > g = {float(g):.6e}  (ratio {float(free_4b_lo/g):.1f}x)")

    #   Stopping rule upper bound on x1: x1 < 1/4 + g + 2^{-m*} <= 1/4 + g + 1/8 < 1/2 (for m* >= 3).
    assert Q(1, 4) + g + Q(1, 8) < Q(1, 2)
    print("  All exact rational inequalities PASSED.")


def verify_exhaustive_box_blocking():
    print("\n=== PART 2: EXHAUSTIVE STRING-LEVEL BLOCKING AUDIT (k=8,9; gaps d=1..5) ===")
    expected_upper = {
        # (src, tgt, d): (max_pref, max_suff)
        # B0 -> B0
        ("B0", "B0", 1): (Q(0), Q(0)),
        ("B0", "B0", 2): (Q(0), Q(0)),
        ("B0", "B0", 3): (Q(0), Q(0)),
        ("B0", "B0", 4): (Q(1, 16), Q(1, 16)),
        ("B0", "B0", 5): (Q(1, 16), Q(1, 16)),
        # B0 -> B1
        ("B0", "B1", 1): (Q(1, 2), Q(0)),
        ("B0", "B1", 2): (Q(1, 4), Q(0)),
        ("B0", "B1", 3): (Q(3, 8), Q(0)),
        ("B0", "B1", 4): (Q(5, 16), Q(0)),
        ("B0", "B1", 5): (Q(5, 16), Q(0)),
        # B1 -> B1
        ("B1", "B1", 1): (Q(1, 2), Q(0)),
        ("B1", "B1", 2): (Q(1, 4), Q(0)),
        ("B1", "B1", 3): (Q(3, 8), Q(0)),
        ("B1", "B1", 4): (Q(5, 16), Q(1, 16)),
        ("B1", "B1", 5): (Q(5, 16), Q(1, 16)),
        # B1 -> B2 and B2 -> B1 (ZERO everywhere!)
        ("B1", "B2", 1): (Q(0), Q(0)), ("B1", "B2", 2): (Q(0), Q(0)),
        ("B1", "B2", 3): (Q(0), Q(0)), ("B1", "B2", 4): (Q(0), Q(0)), ("B1", "B2", 5): (Q(0), Q(0)),
        ("B2", "B1", 1): (Q(0), Q(0)), ("B2", "B1", 2): (Q(0), Q(0)),
        ("B2", "B1", 3): (Q(0), Q(0)), ("B2", "B1", 4): (Q(0), Q(0)), ("B2", "B1", 5): (Q(0), Q(0)),
    }
    for k in [8, 9]:
        boxes = ["B0", "B1", "B2", "Bres"]
        src = {b: box_words(b, k) for b in boxes}
        # Disjointness and exact densities
        assert set(src["B0"]).isdisjoint(src["B1"])
        assert set(src["B0"]).isdisjoint(src["B2"])
        assert set(src["B1"]).isdisjoint(src["B2"])
        assert set(src["Bres"]).isdisjoint(set(src["B0"]) | set(src["B1"]) | set(src["B2"]))
        assert Q(len(src["B0"]), 1 << k) == Q(1, 256)
        assert Q(len(src["B1"]), 1 << k) == Q(5, 256)
        assert Q(len(src["B2"]), 1 << k) == Q(5, 256)
        assert Q(len(src["Bres"]), 1 << k) == Q(1, 64)

        for d in [1, 2, 3, 4, 5]:
            l = k + d
            tgt = {b: set(box_words(b, l)) for b in boxes}
            # Verify Bres has ZERO interaction with B0, B1, B2 in either direction!
            for sb in ["B0", "B1", "B2"]:
                for w in src[sb]:
                    for e in range(1 << d):
                        ext = format(e, f"0{d}b")
                        assert (w + ext) not in tgt["Bres"]
                        assert (ext + w) not in tgt["Bres"]
            # Verify exact blocking bounds for all checked pairs
            for (sb, tb, dd), (ep, es) in expected_upper.items():
                if dd != d:
                    continue
                mp = Q(0); ms = Q(0)
                for w in src[sb]:
                    pc = sum(1 for e in range(1 << d) if (w + format(e, f"0{d}b")) in tgt[tb])
                    sc = sum(1 for e in range(1 << d) if (format(e, f"0{d}b") + w) in tgt[tb])
                    mp = max(mp, Q(pc, 1 << d))
                    ms = max(ms, Q(sc, 1 << d))
                assert mp <= ep and ms <= es, f"Failed {(sb, tb, d)}: got ({mp},{ms}) > ({ep},{es})"
            # Verify exact gap >= 4 lower bounds into B0 (used for overcount!)
            if d >= 4:
                for sb, req_p, req_s in [("B0", Q(1, 16), Q(1, 16)), ("B1", Q(1, 16), Q(0)), ("B2", Q(0), Q(1, 16))]:
                    for w in src[sb]:
                        pc = sum(1 for e in range(1 << d) if (w + format(e, f"0{d}b")) in tgt["B0"])
                        sc = sum(1 for e in range(1 << d) if (format(e, f"0{d}b") + w) in tgt["B0"])
                        assert Q(pc, 1 << d) == req_p and Q(sc, 1 << d) == req_s
        print(f"  k={k}: all densities, disjointness, Bres isolation, and d=1..5 bounds PASSED.")


def verify_subcase_4b_harris_concrete():
    """Verify Subcase 4b protected set W(l) directly on concrete small lengths k=10 -> l=11,12,13."""
    print("\n=== PART 3: CONCRETE END-TO-END SUBCASE 4b AUDIT (k=10 -> l=11,12,13) ===")
    # C_light has strictly shorter words (< k), so test with k=10 and C_light at length 9 in B0 U B1 U B2
    k = 10
    b0_9 = box_words("B0", 9)   # 2 words (weight 2/512)
    b1_9 = box_words("B1", 9)   # 10 words (weight 10/512)
    b2_9 = box_words("B2", 9)   # 10 words (weight 10/512)
    C_light = b0_9 + b1_9 + b2_9  # 22 words of length 9, p = 22/512 < 35/512
    p = Q(len(C_light), 512)

    # All words of length k=10 in Q01 and Q10
    Q01_k = [format(x, f"0{k}b") for x in range(1 << k) if format(x, f"0{k}b")[0] == "0" and format(x, f"0{k}b")[-1] == "1"]
    Q10_k = [format(x, f"0{k}b") for x in range(1 << k) if format(x, f"0{k}b")[0] == "1" and format(x, f"0{k}b")[-1] == "0"]
    Q00_k = [format(x, f"0{k}b") for x in range(1 << k) if format(x, f"0{k}b")[0] == "0" and format(x, f"0{k}b")[-1] == "0"]

    # Blocked in Q00_k, Q01_k, Q10_k by C_light
    C_light_set = set(C_light)
    def blocked_by_light(w):
        return (w[:9] in C_light_set) or (w[-9:] in C_light_set)

    Q00_free = [w for w in Q00_k if not blocked_by_light(w)]
    # Fill all of Q00_free at level k, plus overflow beta = 128/1024 = 1/8 split 64 + 64 into Q01_k, Q10_k
    n1, n2 = 64, 64
    Q01_k.sort(key=lambda s: (s[1:-1].count("1"), s))
    Q10_k.sort(key=lambda s: (s[1:-1].count("1"), s))

    C_ov1 = []; B1_star = set()
    for w in Q01_k:
        B1_star.add(w)
        if not (w[:9] in C_light_set):
            C_ov1.append(w)
            if len(C_ov1) == n1:
                break
    C_ov2 = []; B2_star = set()
    for w in Q10_k:
        B2_star.add(w)
        if not (w[-9:] in C_light_set):
            C_ov2.append(w)
            if len(C_ov2) == n2:
                break

    S1 = set(Q01_k) - B1_star
    S2 = set(Q10_k) - B2_star
    full_code = set(C_light) | set(Q00_free) | set(C_ov1) | set(C_ov2)
    # Check full_code is fix-free!
    for w in full_code:
        if len(w) == 10:
            assert w[:9] not in C_light_set and w[-9:] not in C_light_set

    # Now check actual free density in Q00(l) for l = 11, 12, 13!
    b1 = Q(n1, 1 << k); b2 = Q(n2, 1 << k)
    theory_lo = (Q(1, 4) - b1) * (Q(1, 4) - b2) - p / 2
    for l in [11, 12, 13]:
        free_in_W = 0
        for x in range(1 << l):
            w = format(x, f"0{l}b")
            if w[0] != "0" or w[-1] != "0":
                continue
            if (w[:k] in S1) and (w[-k:] in S2):
                # Check if truly unblocked by ALL of full_code!
                if (w[:9] not in C_light_set) and (w[-9:] not in C_light_set):
                    assert w[:k] not in full_code and w[-k:] not in full_code
                    free_in_W += 1
        actual = Q(free_in_W, 1 << l)
        assert actual >= theory_lo, f"At l={l}: actual={float(actual)} < theory={float(theory_lo)}"
        print(f"  l={l}: actual free density in W(l) = {actual} ({float(actual):.6f}) >= theoretical bound {theory_lo} ({float(theory_lo):.6f})")


if __name__ == "__main__":
    verify_exact_rational_inequalities()
    verify_exhaustive_box_blocking()
    verify_subcase_4b_harris_concrete()
    print("\nALL CHECKS PASSED.")
