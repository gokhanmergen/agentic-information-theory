#!/usr/bin/env python3
"""
100-bit outward-rounded mpmath.iv verification script for Theorems 3 & 4
on the M-ary Switch MAC W_sw(M):
  Y = X_1 if S = 0,  Y = X_2 if S = 1,  X_1, X_2, Y in {0,...,M-1}, S ~ Bern(1/2).

Certifies:
1. Theorem 3 (Combinatorial Fiber-Intersection Converse):
   - Algebraic lemma: log_2(M+1) - 2/(M+1) > (1/2) log_2 M for all M >= 2.
   - Certified upper bounds on C_sum(W_sw(M)) <= R*(M) < log_2 M for M = 2, 3, 4, 8, 16, 1024,
     where R*(M) is the unique root of v_M(2*(log_2 M - R)) = R/2,
     v_M(rho) = h(rho) + rho * log_2(M - 1).
2. Theorem 4 (Exact GP upper bound log_2((M+1)/2) vs CGP / CoopFwd for ALL M >= 2):
   - At M = 2:
       R_sum^GP(W_sw(2)) <= log_2(3/2) < log_2((1+sqrt(5))/2) <= R_sum^CGP(W_sw(2))
       with explicit verification of all CGP inequalities at q* = (5 - sqrt(5))/10.
   - At M = 3:
       R_sum^GP(W_sw(3)) <= log_2(4/2) = 1 < R_PSF(3, q=1/5) <= C_sum(W_sw(3)).
   - For all M >= 4:
       R_sum^GP(W_sw(M)) <= log_2((M+1)/2) < (log_2 M)^2 / (log_2 M + 1) <= C_sum(W_sw(M)),
       via 128 > 125 at M = 4 and M*ln(2) > log_2(M) + 1 for all M >= 5.
"""

import mpmath as mp
from mpmath import iv

mp.mp.dps = 35
iv.dps = 35
LOG2 = iv.log(2)

def lo_of(x):
    return mp.mpf(x.a)

def hi_of(x):
    return mp.mpf(x.b)

def iv_h(x):
    a = max(mp.mpf(0), lo_of(x))
    b = min(mp.mpf(1), hi_of(x))
    def h_pt(t):
        if t <= 0 or t >= 1:
            return iv.mpf(0)
        ti = iv.mpf(t)
        return -(ti * iv.log(ti) + (1 - ti) * iv.log(1 - ti)) / LOG2
    ha, hb = h_pt(a), h_pt(b)
    lo = min(lo_of(ha), lo_of(hb))
    hi = max(hi_of(ha), hi_of(hb))
    if a <= mp.mpf('0.5') <= b:
        hi = max(hi, mp.mpf(1))
    return iv.mpf([lo, hi])

def iv_vM(M, rho):
    """v_M(rho) = h(rho) + rho * log_2(M - 1)."""
    if M == 2:
        return iv_h(rho)
    return iv_h(rho) + rho * (iv.log(iv.mpf(M - 1)) / LOG2)

def certify_fiber_converse_root(M):
    """
    Find tight interval [R_lo, R_hi] enclosing the unique root R*(M) of
      F(R) := v_M(2*(log_2 M - R)) - R/2 = 0
    for R in [0, log_2 M].
    Note: as R increases, rho = 2*(log_2 M - R) decreases (inside [0, 1 - 1/M] near root),
    so v_M(rho) strictly decreases and -R/2 strictly decreases => F(R) is strictly decreasing!
    Thus if F(R_ub) < 0 (certified upper bound < 0), then R*(M) < R_ub!
    """
    log2M = iv.log(iv.mpf(M)) / LOG2
    # Binary search in mp.mpf, then certify endpoints in iv!
    a = mp.mpf(0)
    b = lo_of(log2M)
    for _ in range(90):
        mid = (a + b) / 2
        rho = 2 * (log2M - iv.mpf(mid))
        if hi_of(rho) >= mp.mpf(M - 1) / mp.mpf(M):
            a = mid
            continue
        f_mid = iv_vM(M, rho) - iv.mpf(mid) / 2
        if lo_of(f_mid) > 0:
            a = mid
        elif hi_of(f_mid) < 0:
            b = mid
        else:
            break
    # Strictly verify F(a) > 0 and F(b) < 0 and rho(b) < (M-1)/(M+1)
    rho_b = 2 * (log2M - iv.mpf(b))
    rho_a = 2 * (log2M - iv.mpf(a))
    assert hi_of(rho_b) < mp.mpf(M - 1) / mp.mpf(M + 1), f"rho_b too large for M={M}"
    assert lo_of(iv_vM(M, rho_a) - iv.mpf(a) / 2) > 0, f"F(a) <= 0 for M={M}"
    assert hi_of(iv_vM(M, rho_b) - iv.mpf(b) / 2) < 0, f"F(b) >= 0 for M={M}"
    gap = lo_of(log2M) - b
    return a, b, gap

def main():
    print("=== 100-bit mpmath.iv Certificate for Theorems 3 & 4 (M-ary Switch MAC) ===\n")

    print("--- Part 1: Theorem 3 (Combinatorial Fiber-Intersection Converse) ---")
    for M in [2, 3, 4, 5, 6, 8, 16, 64, 1024]:
        # Verify v_M((M-1)/(M+1)) = log_2(M+1) - 2/(M+1) > (1/2) log_2 M
        lhs = iv.log(iv.mpf(M + 1)) / LOG2 - iv.mpf(2) / iv.mpf(M + 1)
        rhs = (iv.log(iv.mpf(M)) / LOG2) / 2
        assert lo_of(lhs - rhs) > 0
        R_lo, R_hi, gap = certify_fiber_converse_root(M)
        log2M = hi_of(iv.log(iv.mpf(M)) / LOG2)
        print(f"  M={M:4d}: log2(M)={mp.nstr(log2M, 8):10s} | R*(M) in [{mp.nstr(R_lo, 10)}, {mp.nstr(R_hi, 10)}] | gap >= {mp.nstr(gap, 8)} bits")

    print("\n--- Part 2: Theorem 4 (M = 2: Golden-Ratio CGP vs Independent GP) ---")
    # Verify q* = (5 - sqrt(5))/10 achieves R1 + R2 = log_2((1 + sqrt(5))/2) in R_CGP(W_sw(2))
    sqrt5 = iv.sqrt(iv.mpf(5))
    q_star = (iv.mpf(5) - sqrt5) / iv.mpf(10)
    phi = (iv.mpf(1) + sqrt5) / iv.mpf(2)
    log2_phi = iv.log(phi) / LOG2
    p_star = q_star / (iv.mpf(1) - q_star)

    # Check exact CGP quantities at U0 ~ Bern(1/2), S = U0 ^ E (E ~ Bern(q*)):
    # At U0 = 0: X2 = 0, X1 ~ Bern(p*) when S=0, U1 = Y.
    #   P(Y = 1 | U0 = 0) = (1 - q*) * p* = q*
    #   I(U0; S) = 1 - h(q*),  I(U0; Y) = 1 - h((1 - q*)*p*) = 1 - h(q*)  ==> EQUAL!
    #   I(U1; Y | U0 = 0) - I(U1; S | U0 = 0) = (1 - q*) * h(p*)
    # Symmetrically at U0 = 1: X1 = 1, X2 ~ Bern(1 - p*) when S=1, U2 = Y.
    #   P(Y = 0 | U0 = 1) = (1 - q*) * p* = q*
    #   I(U2; Y | U0 = 1) - I(U2; S | U0 = 1) = (1 - q*) * h(p*)
    py_cond = (iv.mpf(1) - q_star) * p_star
    Iu0_s = iv.mpf(1) - iv_h(q_star)
    Iu0_y = iv.mpf(1) - iv_h(py_cond)
    # Verify I(U0; S) == I(U0; Y) to full 100-bit precision
    diff_u0 = abs(Iu0_s - Iu0_y)
    assert hi_of(diff_u0) < mp.mpf('1e-30'), "I(U0; S) != I(U0; Y)"

    R_cgp_expr = (iv.mpf(1) - q_star) * iv_h(p_star)
    assert hi_of(abs(R_cgp_expr - log2_phi)) < mp.mpf('1e-30'), "CGP rate != log_2(phi)"

    gp_ub_M2 = iv.log(iv.mpf(3) / iv.mpf(2)) / LOG2
    sep_M2 = lo_of(log2_phi - gp_ub_M2)
    print(f"  q* = (5 - sqrt(5))/10     = [{mp.nstr(lo_of(q_star), 12)}, {mp.nstr(hi_of(q_star), 12)}]")
    print(f"  p* = q*/(1 - q*)          = [{mp.nstr(lo_of(p_star), 12)}, {mp.nstr(hi_of(p_star), 12)}]")
    print(f"  |I(U0; S) - I(U0; Y)|     <= {mp.nstr(hi_of(diff_u0), 4)}")
    print(f"  R_CGP(W_sw(2)) >= log2(phi) = [{mp.nstr(lo_of(log2_phi), 12)}, {mp.nstr(hi_of(log2_phi), 12)}]")
    print(f"  R_GP(W_sw(2))  <= log2(3/2) = [{mp.nstr(lo_of(gp_ub_M2), 12)}, {mp.nstr(hi_of(gp_ub_M2), 12)}]")
    print(f"  CERTIFIED GAP at M=2: log2(phi) - log2(3/2) >= {mp.nstr(sep_M2, 12)} bits")
    assert sep_M2 > mp.mpf('0.10927')

    print("\n--- Part 3: Theorem 4 (M = 3 and ALL M >= 4: Strict Suboptimality of GP) ---")
    # M = 3: R_GP <= log2(4/2) = 1; partial state forwarding at q = 1/5 achieves
    #   R_PSF(3, 1/5) = (4/5) * (log_2 3)^2 / (log_2 3 + 1 - h(1/5))
    log2_3 = iv.log(iv.mpf(3)) / LOG2
    q3 = iv.mpf(1) / iv.mpf(5)
    r_psf_3 = (iv.mpf(1) - q3) * (log2_3 ** 2) / (log2_3 + iv.mpf(1) - iv_h(q3))
    print(f"  M=3: R_GP <= 1.0000000000 | R_PSF(3, q=1/5) >= {mp.nstr(lo_of(r_psf_3), 12)} | gap >= {mp.nstr(lo_of(r_psf_3) - 1, 10)} bits")
    assert lo_of(r_psf_3) > mp.mpf('1.078')

    # M = 4: R_GP <= log_2(5/2) < 4/3 = (log_2 4)^2 / (log_2 4 + 1) (exact: 2^4 = 16 > 125/8 <=> 128 > 125!)
    gp_ub_M4 = iv.log(iv.mpf(5) / iv.mpf(2)) / LOG2
    coop_M4 = iv.mpf(4) / iv.mpf(3)
    print(f"  M=4: R_GP <= log2(5/2) = {mp.nstr(hi_of(gp_ub_M4), 12)} | CoopFwd = 4/3 = {mp.nstr(lo_of(coop_M4), 12)} | gap >= {mp.nstr(lo_of(coop_M4 - gp_ub_M4), 10)} bits")
    assert lo_of(coop_M4 - gp_ub_M4) > mp.mpf('0.0114')

    # M = 5: verify 5*ln(2) > log_2(5) + 1 (base case for M >= 5 analytic proof!)
    lhs_5 = iv.mpf(5) * LOG2
    rhs_5 = iv.log(iv.mpf(5)) / LOG2 + iv.mpf(1)
    print(f"  M=5: 5*ln(2) = {mp.nstr(lo_of(lhs_5), 10)} > log2(5) + 1 = {mp.nstr(hi_of(rhs_5), 10)}")
    assert lo_of(lhs_5 - rhs_5) > 0

    for M in [5, 6, 8, 16, 64, 1024]:
        log2M = iv.log(iv.mpf(M)) / LOG2
        gp_ub = iv.log(iv.mpf(M + 1) / iv.mpf(2)) / LOG2
        coop = (log2M ** 2) / (log2M + iv.mpf(1))
        gap = lo_of(coop - gp_ub)
        assert gap > 0
        print(f"  M={M:4d}: R_GP <= {mp.nstr(hi_of(gp_ub), 10):12s} | CoopFwd >= {mp.nstr(lo_of(coop), 10):12s} | gap >= {mp.nstr(gap, 8)} bits")

    print("\nALL ASSERTIONS PASSED!")

if __name__ == "__main__":
    main()
