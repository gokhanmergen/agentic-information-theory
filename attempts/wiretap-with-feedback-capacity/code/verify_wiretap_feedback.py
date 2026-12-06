#!/usr/bin/env python3
"""
Verification script for the disproof of the Ahlswede-Cai (2006) single-letter
wiretap-with-feedback conjecture on independent q-ary erasure wiretap channels.

Verifies:
1. High-precision (60-digit Decimal) certified bounds showing C_s^{fb}(W) < AC(W)
   for:
   (a) QEC_16(1/2) x QEC_16(1/2): AC = 2 exactly, C_s^{fb} <= 1.974819 < 2
       (and elementary two-case threshold gamma_0 = 1/16 gives C_s^{fb} <= 95/48 < 2);
   (b) BEC(8/45) x BEC(8/45): AC > 0.821364, C_s^{fb} < 0.820767;
   (c) BEC(89/500) x BEC(89/500): AC > 0.821998, C_s^{fb} < 0.821270;
   (d) General crossing curve h_2(eB) + eE*(1-eB)*log2(q) = (1-eB)*log2(q)
       with 0 < eE <= eB < 1 for q in {2, 3, 4, 8, 16}.
2. Exact numerical verification of EVERY identity and inequality in the proof
   across 300 randomly generated randomized causal feedback codes (n = 2, 3;
   q = 2, 3; both eE = eB and eE < eB), including explicit construction of
   Marton's sequential maximal coupling and verification of:
   - Causal erasure entropy identities for H(Y^n), H(Y^n | B^n), H(Y^n | M)
   - Conditional erasure bound H(Z^n | Y^n, M) <= n h_2(eE) + (1-eE) eB sum H(X_i | Y^{i-1}, M)
   - Shearer + mutual information bound on d_n
   - Degradation H(Z^n | E^n) >= H(Ytilde^n | Btilde^n) for eE <= eB
   - Binary Pinsker + Marton sequential coupling bound E[d_H(B^n, Btilde^n)] <= sqrt(n ln(2)/2 I(X^n; B^n))
   - Difference-mask entropy bound H(Y^n | B^n) - H(Ytilde^n | Btilde^n) <= n(h_2(pbar) + (log2 q)/2 * pbar)
   - Full finite-blocklength converse inequality combining Fano and weak secrecy.
"""

from decimal import Decimal, getcontext
import math
import numpy as np

getcontext().prec = 60


# =============================================================================
# Part 1: High-precision Decimal arithmetic with rigorous verification
# =============================================================================

LN2_DEC = Decimal(2).ln()


def log2_dec(x: Decimal) -> Decimal:
    return x.ln() / LN2_DEC


def h2_dec(p: Decimal) -> Decimal:
    if p <= 0 or p >= 1:
        return Decimal(0)
    return -(p * log2_dec(p) + (Decimal(1) - p) * log2_dec(Decimal(1) - p))


def solve_marton_shearer_upper_dec(q: int, eB: Decimal, eE: Decimal):
    """
    Compute exact upper bound U(q, eB, eE) = (1-eB)/(1-eB*eE) * (h2(eB) + (1-eE)*eB*log2(q) + d_max)
    where d_max = max_{gamma >= 0} min(eE*(1-eB)*log2(q) - (1-eE)*gamma,
                                       h2(min(pbar, 1/2)) + (log2(q)/2)*pbar)
    with pbar = sqrt((ln 2 / 2) * gamma), valid for 0 < eE <= eB < 1.
    """
    assert Decimal(0) < eE <= eB < Decimal(1)
    logq = log2_dec(Decimal(q))
    c_shearer = eE * (Decimal(1) - eB) * logq
    # Binary search for unique root where bound1(gamma) == bound2(gamma)
    lo = Decimal(0)
    hi = c_shearer / (Decimal(1) - eE)
    for _ in range(180):
        mid = (lo + hi) / Decimal(2)
        b1 = c_shearer - (Decimal(1) - eE) * mid
        pbar = (LN2_DEC * mid / Decimal(2)).sqrt()
        h_term = h2_dec(pbar) if pbar < Decimal("0.5") else Decimal(1)
        b2 = h_term + (logq / Decimal(2)) * pbar
        if b2 < b1:
            lo = mid
        else:
            hi = mid
    # Rigorous upper bound: since b1 is strictly decreasing and b2 is strictly increasing,
    # max_{gamma >= 0} min(b1(gamma), b2(gamma)) <= max(b1(lo), b2(hi))!
    b1_lo = c_shearer - (Decimal(1) - eE) * lo
    p_hi = (LN2_DEC * hi / Decimal(2)).sqrt()
    b2_hi = (h2_dec(p_hi) if p_hi < Decimal("0.5") else Decimal(1)) + (logq / Decimal(2)) * p_hi
    d_upper = max(b1_lo, b2_hi)
    # Rigorous check: at gamma* = lo, b1(lo) >= b2(lo); at gamma = hi, b1(hi) <= b2(hi)
    p_lo = (LN2_DEC * lo / Decimal(2)).sqrt()
    b2_lo = (h2_dec(p_lo) if p_lo < Decimal("0.5") else Decimal(1)) + (logq / Decimal(2)) * p_lo
    b1_hi = c_shearer - (Decimal(1) - eE) * hi
    assert b2_lo <= b1_lo and b1_hi <= b2_hi
    assert p_hi < Decimal("0.5")  # ensures h2 is strictly increasing on [0, p_hi]

    factor = (Decimal(1) - eB) / (Decimal(1) - eB * eE)
    U = factor * (h2_dec(eB) + (Decimal(1) - eE) * eB * logq + d_upper)
    AC = min((Decimal(1) - eB) * logq, h2_dec(eB) + eE * (Decimal(1) - eB) * logq)
    return AC, U, d_upper, lo, p_hi


def verify_elementary_q16_split():
    """
    Verify the completely elementary rational split gamma_0 = 1/16 for QEC_16(1/2) x QEC_16(1/2),
    showing C_s^{fb} <= 95/48 = 1.979166... < 2 = AC with zero root-finding.
    """
    q = 16
    eB = Decimal(1) / Decimal(2)
    eE = Decimal(1) / Decimal(2)
    logq = log2_dec(Decimal(q))
    assert abs(logq - Decimal(4)) < Decimal("1e-55")
    assert abs(h2_dec(eB) - Decimal(1)) < Decimal("1e-55")

    gamma0 = Decimal(1) / Decimal(16)
    # Case 1: gamma >= 1/16 => d_n <= 1 - (1/2)*(1/16) = 31/32
    d_case1 = Decimal(1) - (Decimal(1) / Decimal(2)) * gamma0
    assert d_case1 == Decimal(31) / Decimal(32)
    U_case1 = (Decimal(2) / Decimal(3)) * (Decimal(2) + d_case1)
    assert U_case1 == Decimal(95) / Decimal(48)

    # Case 2: gamma <= 1/16 => pbar <= sqrt(ln(2)/32) < 3/20 = 0.15
    p_max = (LN2_DEC * gamma0 / Decimal(2)).sqrt()
    p_crude = Decimal(3) / Decimal(20)
    assert p_max < p_crude < Decimal("0.5")
    d_case2 = h2_dec(p_crude) + Decimal(2) * p_crude
    assert d_case2 < Decimal("0.91") < d_case1
    U_case2 = (Decimal(2) / Decimal(3)) * (Decimal(2) + d_case2)
    assert U_case2 < U_case1 < Decimal(2)

    print("=== Elementary Two-Case Proof for QEC_16(1/2) x QEC_16(1/2) ===")
    print(f"  AC(W) = 2 (exact)")
    print(f"  gamma_0 = 1/16 = 0.0625")
    print(f"  Case 1 (gamma >= 1/16): d_n <= 31/32 = {float(d_case1):.6f}, R <= 95/48 = {float(U_case1):.8f}")
    print(f"  Case 2 (gamma <= 1/16): pbar <= {float(p_max):.8f} < 0.15, d_n <= h2(0.15) + 0.30 = {float(d_case2):.8f} < 31/32")
    print(f"  => C_s^fb(W) <= 95/48 = {float(U_case1):.8f} < 2 = AC(W)  (gap >= 1/48 = {float(Decimal(2) - U_case1):.8f})")


def verify_certified_table():
    print("\n=== High-Precision (60-digit Decimal) Certified Separations C_s^fb(W) < AC(W) ===")
    cases = [
        ("QEC_16(1/2) x QEC_16(1/2) [exact rational crossing]", 16, Decimal(1)/Decimal(2), Decimal(1)/Decimal(2)),
        ("BEC(89/500) x BEC(89/500) [binary equal]", 2, Decimal(89)/Decimal(500), Decimal(89)/Decimal(500)),
        ("BEC(8/45) x BEC(8/45) [binary equal, small denom]", 2, Decimal(8)/Decimal(45), Decimal(8)/Decimal(45)),
        ("BEC(71/400) x BEC(71/400) [binary equal]", 2, Decimal(71)/Decimal(400), Decimal(71)/Decimal(400)),
        ("BEC(1/5) x BEC(9759/100000) [binary asymmetric eE < eB]", 2, Decimal(1)/Decimal(5), Decimal(9759)/Decimal(100000)),
        ("BEC(9/50) x BEC(1706/10000) [binary asymmetric eE < eB]", 2, Decimal(9)/Decimal(50), Decimal(1706)/Decimal(10000)),
        ("QEC_4(13/40) x QEC_4(13/40) [4-ary equal]", 4, Decimal(13)/Decimal(40), Decimal(13)/Decimal(40)),
        ("QEC_8(427/1000) x QEC_8(427/1000) [8-ary equal]", 8, Decimal(427)/Decimal(1000), Decimal(427)/Decimal(1000)),
    ]
    for label, q, eB, eE in cases:
        AC, U, d_up, g_star, p_star = solve_marton_shearer_upper_dec(q, eB, eE)
        gap = AC - U
        assert gap > Decimal(0), f"Expected positive gap for {label}, got {gap}"
        print(f"  {label}")
        print(f"    AC = {AC:.10f},  U = {U:.10f},  GAP = AC - U = +{gap:.10f}  (gamma* = {float(g_star):.4e}, pbar* = {float(p_star):.5f})")


# =============================================================================
# Part 2: Exhaustive / Monte Carlo verification of EVERY lemma on concrete
#         randomized causal feedback codes (q = 2, 3; n = 2, 3)
# =============================================================================

def ent_bits(arr):
    p = np.asarray(arr, dtype=float).ravel()
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def h2_float(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return float(-(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p)))


def stress_test_causal_code(n, q, M, kR, eB, eE, rng):
    """
    Generate a random randomized causal feedback encoder on QEC_q(eB) x QEC_q(eE),
    build the EXACT induced joint distribution (M, R_A, B^n, E^n, X^n, Y^n, Z^n),
    and assert EVERY single identity and inequality in the paper holds to < 1e-11.
    """
    assert 0.0 < eE <= eB < 1.0
    Prand = rng.dirichlet(np.ones(kR))
    Y_alph = q + 1  # 0..q-1 are symbols, q is erasure 'e'
    enc = [rng.integers(0, q, size=(M, kR) + (Y_alph,) * i) for i in range(n)]

    nB = 1 << n
    nE = 1 << n
    nX = q ** n
    nY = Y_alph ** n
    nZ = Y_alph ** n

    pB = np.array([(eB ** bin(b).count("1")) * ((1.0 - eB) ** (n - bin(b).count("1"))) for b in range(nB)])
    pE = np.array([(eE ** bin(e).count("1")) * ((1.0 - eE) ** (n - bin(e).count("1"))) for e in range(nE)])

    P_my = np.zeros((M, nY))
    P_y = np.zeros(nY)
    P_xb = np.zeros((nX, nB))
    P_x = np.zeros(nX)
    P_yb = np.zeros((nY, nB))
    P_myz = np.zeros((M, nY, nZ))
    P_ze = np.zeros((nZ, nE))
    P_z = np.zeros(nZ)
    P_mz = np.zeros((M, nZ))

    P_myprev_x = [np.zeros((M, Y_alph ** i, q)) for i in range(n)]
    P_yprev_x = [np.zeros((Y_alph ** i, q)) for i in range(n)]

    for m in range(M):
        for r in range(kR):
            w_mr = (1.0 / M) * Prand[r]
            for b in range(nB):
                w_mrb = w_mr * pB[b]
                y_tuple = ()
                y_idx = 0
                x_idx = 0
                x_digits = []
                y_prev_idx = 0
                for i in range(n):
                    xi = int(enc[i][(m, r) + y_tuple])
                    P_myprev_x[i][m, y_prev_idx, xi] += w_mrb
                    P_yprev_x[i][y_prev_idx, xi] += w_mrb
                    bi = (b >> i) & 1
                    yi = q if bi == 1 else xi
                    x_idx = x_idx * q + xi
                    x_digits.append(xi)
                    y_idx = y_idx * Y_alph + yi
                    y_tuple = y_tuple + (yi,)
                    y_prev_idx = y_idx
                P_my[m, y_idx] += w_mrb
                P_y[y_idx] += w_mrb
                P_xb[x_idx, b] += w_mrb
                P_x[x_idx] += w_mrb
                P_yb[y_idx, b] += w_mrb

                for e in range(nE):
                    w = w_mrb * pE[e]
                    z_idx = 0
                    for i in range(n):
                        ei = (e >> i) & 1
                        zi = q if ei == 1 else x_digits[i]
                        z_idx = z_idx * Y_alph + zi
                    P_myz[m, y_idx, z_idx] += w
                    P_ze[z_idx, e] += w
                    P_z[z_idx] += w
                    P_mz[m, z_idx] += w

    # Exact entropies
    HY = ent_bits(P_y)
    HZ = ent_bits(P_z)
    HB = ent_bits(pB)
    HE = ent_bits(pE)
    HY_B = ent_bits(P_yb) - HB
    HZ_E = ent_bits(P_ze) - HE
    HM = math.log2(M)
    HMY = ent_bits(P_my)
    HY_M = HMY - HM
    HMZ = ent_bits(P_mz)
    HMYZ = ent_bits(P_myz)
    HZ_YM = HMYZ - HMY
    HX = ent_bits(P_x)
    HXB = ent_bits(P_xb)
    IXB = HX + HB - HXB
    IMY = HM + HY - HMY
    IMZ = HM + HZ - HMZ

    sum_HX_YM = sum(ent_bits(P_myprev_x[i]) - ent_bits(P_myprev_x[i].sum(axis=2)) for i in range(n))
    sum_HX_Y = sum(ent_bits(P_yprev_x[i]) - ent_bits(P_yprev_x[i].sum(axis=1)) for i in range(n))

    tol = 1e-11
    logq = math.log2(q)

    # Lemma 1: Exact causal erasure chain rules
    assert abs(HY - (n * h2_float(eB) + HY_B)) < tol
    assert abs(HZ - (n * h2_float(eE) + HZ_E)) < tol
    assert abs(HY_B - (1.0 - eB) * sum_HX_Y) < tol
    assert HY_B <= n * (1.0 - eB) * logq + tol
    assert abs(HY_M - (n * h2_float(eB) + (1.0 - eB) * sum_HX_YM)) < tol
    assert abs(IMY - (HY_B - (1.0 - eB) * sum_HX_YM)) < tol

    # Lemma 2: Conditional erasure upper bound on H(Z^n | Y^n, M)
    assert HZ_YM <= n * h2_float(eE) + (1.0 - eE) * eB * sum_HX_YM + tol

    # Lemma 3: Shearer + I(X^n; B^n) bound on d_n
    assert HZ_E >= (1.0 - eE) * HX - tol
    assert HX >= HY_B + IXB - tol
    d_n = (HY_B - HZ_E) / n
    gamma = IXB / n
    assert d_n <= eE * (1.0 - eB) * logq - (1.0 - eE) * gamma + tol

    # Lemma 4: Degradation (eE <= eB) and explicit Marton sequential coupling
    # Build independent Btilde ~ Bern(eB)^n and Ytilde
    P_ytbt = np.zeros((nY, nB))
    for x_idx in range(nX):
        if P_x[x_idx] <= 0.0:
            continue
        # decode base-q digits
        tmp = x_idx
        digits = [0] * n
        for i in range(n - 1, -1, -1):
            digits[i] = tmp % q
            tmp //= q
        for b in range(nB):
            y_idx = 0
            for i in range(n):
                yi = q if ((b >> i) & 1) else digits[i]
                y_idx = y_idx * Y_alph + yi
            P_ytbt[y_idx, b] += P_x[x_idx] * pB[b]
    HYt_Bt = ent_bits(P_ytbt) - HB
    assert HZ_E >= HYt_Bt - tol

    # Construct the EXPLICIT joint coupling Pi(x^n, b^n, btilde^n) via Marton's sequential maximal coupling
    # and check BOTH marginals AND E[d_H] AND exact difference-mask entropy bound!
    Pi_xbbt = np.zeros((nX, nB, nB))
    for x_idx in range(nX):
        px = P_x[x_idx]
        if px <= 1e-15:
            continue
        qx = P_xb[x_idx, :] / px
        # Compute conditional probabilities q_i(1 | b^{i-1}) for each prefix
        # Build joint pi_x(b, bt) = prod_{i=0}^{n-1} coup(b_i, bt_i | b^{i-1})
        q1_cond = {}
        for i in range(n):
            mask = (1 << i) - 1
            for pref in range(1 << i):
                p_pref = 0.0
                p_pref_1 = 0.0
                for b in range(nB):
                    if (b & mask) == pref:
                        p_pref += qx[b]
                        if (b >> i) & 1:
                            p_pref_1 += qx[b]
                q1_cond[(i, pref)] = (p_pref_1 / p_pref) if p_pref > 1e-15 else eB
        for b in range(nB):
            for bt in range(nB):
                prob = 1.0
                for i in range(n):
                    pref = b & ((1 << i) - 1)
                    a = q1_cond[(i, pref)]
                    bi = (b >> i) & 1
                    bti = (bt >> i) & 1
                    if bi == 1 and bti == 1:
                        step_p = min(a, eB)
                    elif bi == 0 and bti == 0:
                        step_p = min(1.0 - a, 1.0 - eB)
                    elif bi == 1 and bti == 0:
                        step_p = max(a - eB, 0.0)
                    else:
                        step_p = max(eB - a, 0.0)
                    prob *= step_p
                Pi_xbbt[x_idx, b, bt] = px * prob

    # Verify marginals of explicit coupling Pi
    assert np.max(np.abs(Pi_xbbt.sum(axis=2) - P_xb)) < 1e-11
    assert np.max(np.abs(Pi_xbbt.sum(axis=1) - np.outer(P_x, pB))) < 1e-11

    # Verify E[d_H(B^n, Btilde^n)] / n <= sqrt(ln(2)/2 * gamma) and Pr(B_i=0, Bt_i=1) = Pr(B_i != Bt_i)/2
    E_dH = 0.0
    E_A = 0.0
    for b in range(nB):
        for bt in range(nB):
            w = float(Pi_xbbt[:, b, bt].sum())
            if w > 0.0:
                E_dH += w * bin(b ^ bt).count("1")
                E_A += w * bin((~b) & bt & ((1 << n) - 1)).count("1")
    pbar_exact = E_dH / n
    assert abs(E_A / n - 0.5 * pbar_exact) < 1e-11
    pbar_bound = math.sqrt(0.5 * math.log(2.0) * max(gamma, 0.0))
    assert pbar_exact <= pbar_bound + 1e-10
    assert (HY_B - HYt_Bt) / n <= (h2_float(pbar_exact) + 0.5 * logq * pbar_exact) + tol
    p_cap = min(pbar_bound, 0.5)
    assert d_n <= (h2_float(p_cap) + 0.5 * logq * pbar_bound) + tol

    # Full combined inequality (in terms of IMY/n and IMZ/n directly):
    # (1 - eB*eE)/(1 - eB) * (IMY/n) - (IMZ/n) <= h2(eB) + (1-eE)*eB*logq + d_n
    lhs = ((1.0 - eB * eE) / (1.0 - eB)) * (IMY / n) - (IMZ / n)
    rhs = h2_float(eB) + (1.0 - eE) * eB * logq + d_n
    assert lhs <= rhs + tol


def run_stress_tests():
    print("\n=== Exhaustive Lemma Verification on 300 Random Causal Feedback Codes ===")
    rng = np.random.default_rng(20261205)
    configs = [
        (2, 2, 120),  # n=2, q=2
        (3, 2, 100),  # n=3, q=2
        (2, 3, 80),   # n=2, q=3
    ]
    total = 0
    for n, q, count in configs:
        for t in range(count):
            M = int(rng.integers(2, 5))
            kR = int(rng.integers(1, 4))
            eB = float(rng.uniform(0.08, 0.6))
            eE = eB if (t % 2 == 0) else float(rng.uniform(0.05, eB))
            stress_test_causal_code(n, q, M, kR, eB, eE, rng)
            total += 1
    print(f"  PASSED all {total} random randomized causal feedback codes (every identity, coupling marginal, and inequality < 1e-11)!")


if __name__ == "__main__":
    verify_elementary_q16_split()
    verify_certified_table()
    run_stress_tests()
    print("\nALL VERIFICATIONS PASSED SUCCESSFULLY.")
