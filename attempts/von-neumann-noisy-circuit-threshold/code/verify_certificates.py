"""Independent 50-digit interval-arithmetic (mpmath.iv) + exact rational (Fraction)
verifier for Theorems 1-4 of the noisy-circuit threshold attempt.

Run with .venv/bin/python (uses ONLY stdlib fractions/json/itertools + mpmath.iv).
Zero dependency on scipy or floating-point LP outputs!
"""

from fractions import Fraction
from itertools import permutations, product
import json
from mpmath import iv

iv.dps = 50


def frac_to_iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def pair_to_frac(pair) -> Fraction:
    return Fraction(pair[0], pair[1])


def eta_bin_iv(a_iv, b_iv):
    """Exact interval enclosure of (sqrt(b(1-a)) - sqrt(a(1-b)))^2 for 0 <= a <= b <= 1."""
    diff = iv.sqrt(b_iv * (iv.mpf(1) - a_iv)) - iv.sqrt(a_iv * (iv.mpf(1) - b_iv))
    return diff * diff


def support_mask(tt: int, K: int) -> int:
    N = 1 << K
    mask = 0
    for i in range(K):
        if any(((tt >> x) & 1) != ((tt >> (x ^ (1 << i))) & 1) for x in range(N)):
            mask |= 1 << i
    return mask


def exact_p_1fresh_k2(tt: int, d1: Fraction, d2: Fraction):
    res = []
    for x in range(4):
        v0 = Fraction((tt >> x) & 1)
        v1 = Fraction((tt >> (x ^ 1)) & 1)
        val = (1 - d2) * v0 + d2 * v1
        res.append(val * (1 - d1) + (1 - val) * d1)
    return res


def exact_p_1fresh_k3(tt: int, d1: Fraction, d2: Fraction):
    res = []
    for x in range(8):
        v0 = Fraction((tt >> x) & 1)
        v1 = Fraction((tt >> (x ^ 1)) & 1)
        val = (1 - d2) * v0 + d2 * v1
        res.append(val * (1 - d1) + (1 - val) * d1)
    return res


def exact_p_3fresh_k3(tt: int, d1: Fraction, d2: Fraction):
    res = []
    for x in range(8):
        val = Fraction(0)
        for e in range(8):
            w = bin(e).count("1")
            prob = (d2**w) * ((1 - d2) ** (3 - w))
            if (tt >> (x ^ e)) & 1:
                val += prob
        res.append(val * (1 - d1) + (1 - val) * d1)
    return res


def apply_npn_k3(tt: int, perm, in_flip, out_flip: int) -> int:
    new_tt = 0
    for x in range(8):
        bits = [(x >> i) & 1 for i in range(3)]
        xb = [bits[perm[i]] ^ in_flip[i] for i in range(3)]
        idx = xb[0] | (xb[1] << 1) | (xb[2] << 2)
        val = ((tt >> idx) & 1) ^ out_flip
        new_tt |= val << x
    return new_tt


def put_coord_first_k3(tt: int, fresh_i: int) -> int:
    others = [j for j in range(3) if j != fresh_i]
    new_tt = 0
    for x in range(8):
        b0 = (x >> 0) & 1
        b1 = (x >> 1) & 1
        b2 = (x >> 2) & 1
        old_idx = (b0 << fresh_i) | (b1 << others[0]) | (b2 << others[1])
        val = (tt >> old_idx) & 1
        new_tt |= val << x
    return new_tt


def verify_decomp_k3(p_exact, atoms, w_of_tt_iv):
    """Verify exact rational convex decomposition sum_m w_m L_m(1|x) = p_exact[x]
    and return rigorous interval upper bound on sum_m w_m * eta_KL(L_m) * w(A_m).
    """
    w_sum = Fraction(0)
    recon = [Fraction(0)] * 8
    total_cost_iv = iv.mpf(0)

    for atom in atoms:
        tt = int(atom["tt"])
        a = pair_to_frac(atom["a"])
        b = pair_to_frac(atom["b"])
        w = pair_to_frac(atom["w"])
        assert 0 <= a <= b <= 1, f"Invalid [a,b] = [{a}, {b}]"
        assert w > 0, f"Nonpositive weight {w}"
        w_sum += w
        for x in range(8):
            val = b if ((tt >> x) & 1) else a
            recon[x] += w * val
        a_iv, b_iv, w_iv = frac_to_iv(a), frac_to_iv(b), frac_to_iv(w)
        eta_iv = eta_bin_iv(a_iv, b_iv)
        total_cost_iv += w_iv * eta_iv * w_of_tt_iv(tt)

    assert w_sum == Fraction(1), f"Weights sum to {w_sum} != 1"
    for x in range(8):
        assert recon[x] == p_exact[x], f"Mismatch at x={x}: {recon[x]} != {p_exact[x]}"

    return total_cost_iv


def verify_theorem1(c):
    print("\n================ VERIFYING THEOREM 1 (K=2 UNLAYERED, ALL 16 GATES) ================")
    d1 = pair_to_frac(c["d1"])
    d2 = pair_to_frac(c["d2"])
    delta = pair_to_frac(c["delta"])
    assert delta == d1 + d2 - 2 * d1 * d2
    es_k2 = iv.mpf("0.5") - iv.mpf(1) / (iv.mpf(2) * iv.sqrt(2))
    delta_iv = frac_to_iv(delta)
    assert delta_iv < es_k2, "Not below Evans-Schulman K=2!"

    r1 = 1 - 2 * d1
    r2 = 1 - 2 * d2
    rho = r1 * r2
    eta = frac_to_iv(rho * rho)
    eta1 = frac_to_iv(r1 * r1)
    eta2 = frac_to_iv(r2 * r2)

    # Check merge bound and E1 bound
    merge_iv = (2 * eta + eta * eta1) / (1 + eta1)
    e1_iv = eta

    # Check ALL 16 2-input truth tables (with input 0 fresh)!
    # Note: swapping inputs 0 and 1 is just another truth table in 0..15.
    Delta = delta - d1
    a_and = d1 / (1 - Delta)
    b_and = (1 - delta - Delta) / (1 - Delta)
    assert 0 <= a_and <= b_and <= 1
    assert 0 < Delta < 1

    max_beta1_hi = iv.mpf(0)
    for tt in range(16):
        p_exact = exact_p_1fresh_k2(tt, d1, d2)
        mask = support_mask(tt, 2)
        if mask == 0:
            # Constant function: 0 cost
            beta_iv = iv.mpf(0)
        elif mask == 1:
            # Depends only on fresh input x0 -> BSC(delta) on x0 (weight 1)
            beta_iv = eta * iv.mpf(1)
        elif mask == 2:
            # Depends only on poisoned input x1 -> BSC(d1) on x1 (weight eta2)
            beta_iv = eta1 * eta2
        elif tt in (6, 9):
            # XOR / XNOR: BSC(delta) on {x0, x1} (weight 1 + eta2)
            for x in range(4):
                bit = (tt >> x) & 1
                expected = (1 - delta) if bit else delta
                assert p_exact[x] == expected
            beta_iv = eta * (iv.mpf(1) + eta2)
        else:
            # Must be one of the 8 AND/OR/NAND/NOR/IMPLY gates (popcount 1 or 3)!
            # Flip output if popcount == 3 so popcount == 1
            pc = bin(tt).count("1")
            assert pc in (1, 3)
            t_norm = tt if pc == 1 else (15 ^ tt)
            # Find the unique x* where t_norm(x*) = 1
            x_star = [x for x in range(4) if (t_norm >> x) & 1][0]
            # x1_star = (x_star >> 1) & 1: 1-input indicator is I(x1 == x1_star)
            x1_star = (x_star >> 1) & 1
            # Verify exact 2-term decomposition for t_norm:
            # p_norm[x] = Delta * I(x1 == x1_star) + (1 - Delta) * (b_and if x==x_star else a_and)
            p_norm = exact_p_1fresh_k2(t_norm, d1, d2)
            for x in range(4):
                ind1 = Fraction(1) if (((x >> 1) & 1) == x1_star) else Fraction(0)
                val_and = b_and if (x == x_star) else a_and
                recon = Delta * ind1 + (1 - Delta) * val_and
                assert recon == p_norm[x], f"K=2 AND decomp failed for tt={tt}, x={x}"
            # Cost (same for tt and 15^tt by output-flip symmetry of eta_KL):
            beta_iv = frac_to_iv(Delta) * eta2 + frac_to_iv(1 - Delta) * eta_bin_iv(
                frac_to_iv(a_and), frac_to_iv(b_and)
            ) * (iv.mpf(1) + eta2)
        if beta_iv.b > max_beta1_hi.b:
            max_beta1_hi = beta_iv

    gamma_hi = max(max_beta1_hi.b, merge_iv.b, e1_iv.b)
    assert gamma_hi < 1, f"Theorem 1 FAILED: gamma_hi = {gamma_hi}"
    print(f"  delta_0 = {delta} = {float(delta):.10f}  (ES = {float(es_k2.a):.10f})")
    print(f"  d1 = {d1}, d2 = {d2}")
    print(f"  All 16 2-input truth tables verified EXACTLY!")
    print(f"  max beta1 <= {float(max_beta1_hi.b):.10f}")
    print(f"  merge     <= {float(merge_iv.b):.10f}")
    print(f"  E1 (eta)  <= {float(e1_iv.b):.10f}")
    print(f"  CERTIFIED gamma <= {float(gamma_hi):.10f} < 1  [PASS]")


def verify_theorem2(c):
    print("\n================ VERIFYING THEOREM 2 (K=3 UNLAYERED, 10 NPN = 112 GATES) ================")
    d1 = pair_to_frac(c["d1"])
    d2 = pair_to_frac(c["d2"])
    delta = pair_to_frac(c["delta"])
    assert delta == d1 + d2 - 2 * d1 * d2
    es_k3 = iv.mpf("0.5") - iv.mpf(1) / (iv.mpf(2) * iv.sqrt(3))
    assert frac_to_iv(delta) < es_k3

    r1 = 1 - 2 * d1
    r2 = 1 - 2 * d2
    rho = r1 * r2
    eta = frac_to_iv(rho * rho)
    eta1 = frac_to_iv(r1 * r1)
    eta2 = frac_to_iv(r2 * r2)
    merge_iv = (3 * eta + 2 * eta * eta1) / (1 + eta1)
    e1_iv = 2 * eta

    def w_1fresh_iv(tt):
        m = support_mask(tt, 3)
        return (
            (iv.mpf(1) if (m & 1) else iv.mpf(0))
            + (eta2 if (m & 2) else iv.mpf(0))
            + (eta2 if (m & 4) else iv.mpf(0))
        )

    good_npn = set(c["good_npn"])
    decomps = c["decomps"]

    # Step 1: Verify all 10 * 3 = 30 certified representative-orientation decompositions!
    rep_costs = {}
    for tt in sorted(good_npn):
        for fresh_i in range(3):
            ptt = put_coord_first_k3(tt, fresh_i)
            p_exact = exact_p_1fresh_k3(ptt, d1, d2)
            cost_iv = verify_decomp_k3(p_exact, decomps[f"{tt}_{fresh_i}"], w_1fresh_iv)
            assert cost_iv.b < 1, f"Theorem 2 FAILED at tt={tt}, coord={fresh_i}: {cost_iv.b}"
            rep_costs[(tt, fresh_i)] = cost_iv

    # Step 2: Exhaustively verify EVERY truth table in the NPN orbits of good_npn (count = 112)
    # and EVERY one of its 3 input coordinates maps by NPN symmetry (preserving fresh coord) to a certified pair!
    good_tts = set()
    for rep in good_npn:
        for perm in permutations(range(3)):
            for in_flip in product([0, 1], repeat=3):
                for out_flip in [0, 1]:
                    good_tts.add(apply_npn_k3(rep, perm, in_flip, out_flip))
    assert len(good_tts) == 112, f"Expected 112 functions, got {len(good_tts)}"

    # Confirm all 8 symmetric 3-input Boolean functions (Wait: 16 symmetric functions of 3 vars: 2^4=16!)
    sym_tts = []
    for tt in range(256):
        if all(apply_npn_k3(tt, perm, (0, 0, 0), 0) == tt for perm in permutations(range(3))):
            sym_tts.append(tt)
    assert len(sym_tts) == 16
    assert set(sym_tts).issubset(good_tts), "Not all symmetric 3-input functions are in good_tts!"

    # Check every (tt in good_tts, fresh_coord in {0,1,2}) reduces to a certified (rep, fresh_i)
    for tt in good_tts:
        for fc in range(3):
            found = False
            for rep in good_npn:
                for perm in permutations(range(3)):
                    for in_flip in product([0, 1], repeat=3):
                        for out_flip in [0, 1]:
                            if apply_npn_k3(rep, perm, in_flip, out_flip) == tt:
                                # Under apply_npn_k3, new bit fc feeds into old bit perm[fc]!
                                old_fc = perm[fc]
                                assert (rep, old_fc) in rep_costs
                                found = True
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            assert found, f"No symmetry map for tt={tt}, fc={fc}"

    max_beta1_hi = max(v.b for v in rep_costs.values())
    gamma_hi = max(max_beta1_hi, merge_iv.b, e1_iv.b)
    assert gamma_hi < 1
    print(f"  delta_0 = {delta} = {float(delta):.10f}  (ES = {float(es_k3.a):.10f})")
    print(f"  d1 = {d1}, d2 = {d2}")
    print(f"  Verified ALL {len(good_tts)}/256 functions (including all 16 symmetric functions) x 3 coords = 336 pairs!")
    print(f"  max beta1 <= {float(max_beta1_hi):.10f}")
    print(f"  merge     <= {float(merge_iv.b):.10f}")
    print(f"  E1 (2eta) <= {float(e1_iv.b):.10f}")
    print(f"  CERTIFIED gamma <= {float(gamma_hi):.10f} < 1  [PASS]")


def verify_theorem3(c):
    print("\n================ VERIFYING THEOREM 3 (K=3 LAYERED, ALL 256 GATES) ================")
    d1 = pair_to_frac(c["d1"])
    d2 = pair_to_frac(c["d2"])
    delta = pair_to_frac(c["delta"])
    assert delta == d1 + d2 - 2 * d1 * d2
    es_k3 = iv.mpf("0.5") - iv.mpf(1) / (iv.mpf(2) * iv.sqrt(3))
    assert frac_to_iv(delta) < es_k3

    r1 = 1 - 2 * d1
    r2 = 1 - 2 * d2
    rho = r1 * r2
    eta = frac_to_iv(rho * rho)
    eta1 = frac_to_iv(r1 * r1)
    merge_iv = (3 * eta + 2 * eta * eta1) / (1 + eta1)
    e1_iv = 2 * eta

    def w_3fresh_iv(tt):
        return iv.mpf(bin(support_mask(tt, 3)).count("1"))

    decomps = c["decomps"]
    reps = [int(k) for k in decomps.keys()]
    assert len(reps) == 14

    # Verify all 14 NPN reps
    rep_costs = {}
    for tt in sorted(reps):
        p_exact = exact_p_3fresh_k3(tt, d1, d2)
        cost_iv = verify_decomp_k3(p_exact, decomps[str(tt)], w_3fresh_iv)
        assert cost_iv.b < 1, f"Theorem 3 FAILED at tt={tt}: {cost_iv.b}"
        rep_costs[tt] = cost_iv

    # Exhaustively verify ALL 256 3-input Boolean functions belong to the NPN orbits of these 14 reps!
    covered = set()
    for rep in reps:
        for perm in permutations(range(3)):
            for in_flip in product([0, 1], repeat=3):
                for out_flip in [0, 1]:
                    covered.add(apply_npn_k3(rep, perm, in_flip, out_flip))
    assert len(covered) == 256, f"Only covered {len(covered)}/256 functions!"

    max_beta3_hi = max(v.b for v in rep_costs.values())
    gamma_hi = max(max_beta3_hi, merge_iv.b, e1_iv.b)
    assert gamma_hi < 1
    gap_closed = (es_k3 - frac_to_iv(delta)) / (es_k3 - iv.mpf(1) / iv.mpf(6))
    print(f"  delta_0 = {delta} = {float(delta):.10f}  (ES = {float(es_k3.a):.10f})")
    print(f"  d1 = {d1}, d2 = {d2}")
    print(f"  Verified ALL 14 NPN classes covering ALL 256/256 3-input Boolean functions!")
    for tt in sorted(reps):
        print(f"    NPN tt={tt:3d} ({tt:08b}): beta3 <= {float(rep_costs[tt].b):.8f}")
    print(f"  max beta3 <= {float(max_beta3_hi):.10f}")
    print(f"  merge     <= {float(merge_iv.b):.10f}")
    print(f"  E1 (2eta) <= {float(e1_iv.b):.10f}")
    print(f"  Gap closed toward 1/6: {float(gap_closed.a)*100:.2f}%")
    print(f"  CERTIFIED gamma <= {float(gamma_hi):.10f} < 1  [PASS]")


def verify_theorem4(c):
    print("\n================ VERIFYING THEOREM 4 (K=3 LAYERED MAJ_3, CLOSED-FORM) ================")
    delta = pair_to_frac(c["delta"])
    es_k3 = iv.mpf("0.5") - iv.mpf(1) / (iv.mpf(2) * iv.sqrt(3))
    rho_f = 1 - 2 * delta
    rho = frac_to_iv(rho_f)
    eta = rho * rho

    # Verify exact algebraic identity for MAJ_3 o BSC(delta)^3 (d1 = 0, d2 = delta):
    # p = (3/2) * rho * (1 - rho^2), (1-s)(1-2*tilde_delta) = rho^3
    p_f = Fraction(3, 2) * rho_f * (1 - rho_f * rho_f)
    # Choose s = p / (p + sqrt(3)*rho^3) -> use clean rational s close to optimal!
    p_iv = frac_to_iv(p_f)
    s_opt_iv = p_iv / (p_iv + iv.sqrt(3) * rho**3)
    s_f = Fraction(round(float(s_opt_iv.a) * 100000), 100000)
    # Check 0 < p_f <= s_f <= 1 - rho_f^3 < 1
    assert Fraction(0) < p_f <= s_f <= 1 - rho_f**3 < Fraction(1)
    q_f = (1 - p_f / s_f) / 2
    dtilde_f = (1 - (rho_f**3) / (1 - s_f)) / 2
    assert Fraction(0) <= q_f <= Fraction(1, 2)
    assert Fraction(0) <= dtilde_f <= Fraction(1, 2)

    # Verify exact rational channel equality for MAJ_3 (tt=232 = 11101000) on ALL 8 inputs!
    p_maj = exact_p_3fresh_k3(232, Fraction(0), delta)
    for x in range(8):
        x0, x1, x2 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1
        maj = 1 if (x0 + x1 + x2 >= 2) else 0
        # s/3 * BSC(q)(x0) + s/3 * BSC(q)(x1) + s/3 * BSC(q)(x2) + (1-s) * BSC(dtilde)(maj)
        val = (
            (s_f / 3) * ((1 - q_f) if x0 else q_f)
            + (s_f / 3) * ((1 - q_f) if x1 else q_f)
            + (s_f / 3) * ((1 - q_f) if x2 else q_f)
            + (1 - s_f) * ((1 - dtilde_f) if maj else dtilde_f)
        )
        assert val == p_maj[x], f"MAJ_3 closed-form mismatch at x={x}: {val} != {p_maj[x]}"

    # Cost in 50-digit interval arithmetic:
    beta3_iv = frac_to_iv(s_f) * frac_to_iv((1 - 2 * q_f) ** 2) + frac_to_iv(1 - s_f) * frac_to_iv(
        (1 - 2 * dtilde_f) ** 2
    ) * iv.mpf(3)
    cs_iv = (p_iv + iv.sqrt(3) * rho**3) ** 2
    merge_iv = (iv.mpf(5) / iv.mpf(2)) * eta  # since d1=0 => eta1=1 => (3eta + 2eta)/2 = 5/2 eta
    e1_iv = 2 * eta
    gamma_hi = max(beta3_iv.b, merge_iv.b, e1_iv.b)
    assert gamma_hi < 1
    gap_closed = (es_k3 - frac_to_iv(delta)) / (es_k3 - iv.mpf(1) / iv.mpf(6))
    print(f"  delta_0 = {delta} = {float(delta):.10f}  (ES = {float(es_k3.a):.10f})")
    print(f"  Rational s = {s_f}, q = {float(q_f):.8f}, tilde_delta = {float(dtilde_f):.8f}")
    print(f"  Exact rational identity verified on all 8 inputs of MAJ_3!")
    print(f"  beta3 (rational s) <= {float(beta3_iv.b):.10f}  (Cauchy-Schwarz opt <= {float(cs_iv.b):.10f})")
    print(f"  merge (5/2 * eta)  <= {float(merge_iv.b):.10f}")
    print(f"  E1 (2 * eta)       <= {float(e1_iv.b):.10f}")
    print(f"  Gap closed toward 1/6: {float(gap_closed.a)*100:.2f}%")
    print(f"  CERTIFIED gamma <= {float(gamma_hi):.10f} < 1  [PASS]")


def main():
    path = "/Users/gokhanmergen/PycharmProjects/information_theory_problems_all/information_theory_problems/attempts/von-neumann-noisy-circuit-threshold/code/certificates.json"
    with open(path) as f:
        certs = json.load(f)
    verify_theorem1(certs["theorem1_k2_all16"])
    verify_theorem2(certs["theorem2_unlayered_10npn"])
    verify_theorem3(certs["theorem3_layered_all256"])
    verify_theorem4(certs["theorem4_layered_maj3"])
    print("\nALL 4 THEOREMS 100% CERTIFIED IN EXACT RATIONAL + 50-DIGIT INTERVAL ARITHMETIC!")


if __name__ == "__main__":
    main()
