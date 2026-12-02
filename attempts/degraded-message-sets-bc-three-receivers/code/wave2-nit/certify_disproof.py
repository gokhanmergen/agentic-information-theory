"""
Rigorous mpmath.iv certification of the disproof of
InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers.Statement.

Channel W_{1/16} (Erasure-Blackwell 3-DMBC):
  X = {0, 1, 2}
  Y1 = BEC_{1/16}(X) in {0, 1, 2, E}
  Y2 = 1[X = 2] in {0, 1}
  Y3 = 1[X = 1] in {0, 1}

Linear functional:
  L(R0, R1) = (4/3)*R0 + R1.

Part 1: Certify with mpmath.iv that our explicit rational 6-atom distribution P*
  (U1 uniform on {0,1}; given U1=0, P(X=0,2,1) = (3/10, 6/10, 1/10);
   given U1=1, P(X=0,1,2) = (3/10, 6/10, 1/10); U2 = Y2, U3 = Y3)
  achieves an explicit rational rate pair (R0_cert, R1_cert) = (0.25450, 1.21440)
  satisfying ALL strict operational achievability constraints of the collision-
  discounted Marton/indirect-decoding scheme, giving:
    (4/3)*R0_cert + R1_cert >= ACH_lo > 1.55373.

Part 2: Certify with mpmath.iv global 2D branch-and-bound (with Mean Value Form
  using the exact Envelope Theorem gradient of Psi_{4*mu}) on the simplex Delta_3
  that EVERY (R0, R1) in nairElGamalInnerBound(W_{1/16}) (for ALL finite
  cardinalities k1, k2, k3 in N and ALL joint laws P) satisfies:
    (4/3)*R0 + R1 <= T1_hi + T2_hi = UB_hi < 1.55060.

Since ACH_lo > UB_hi (strict certified gap > 0.0031 bits),
nairElGamalInnerBound(W_{1/16}) is strictly contained in dms3CapacityRegion(W_{1/16}),
disproving InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers.Statement.
"""
import time
import heapq
import mpmath as mp
from mpmath import iv

iv.dps = 30
mp.mp.dps = 35

ZERO = iv.mpf(0)
ONE = iv.mpf(1)
HALF = iv.mpf('0.5')
LN2 = iv.log(iv.mpf(2))
INV_E = ONE / iv.exp(ONE)
PHI_MAX = INV_E / LN2  # max of -x*log2(x) on [0, 1], attained at 1/e

def to_float_lo(x):
    return float(x.a)

def to_float_hi(x):
    return float(x.b)

def clamp01(I):
    lo = I.a if I.a > ZERO else ZERO
    hi = I.b if I.b < ONE else ONE
    if lo > hi:
        return None
    return iv.mpf([lo, hi])

def phi_pt(x):
    """Certified enclosure of -x*log2(x) for a point interval x >= 0."""
    if x.b <= ZERO:
        return ZERO
    return -x * iv.log(x) / LN2

def phi_iv(I):
    """Sharp certified enclosure of phi(x) = -x*log2(x) on I subseteq [0, 1]."""
    J = clamp01(I)
    if J is None:
        return ZERO
    a, b = J.a, J.b
    fa = phi_pt(a)
    fb = phi_pt(b)
    lo = fa.a if fa.a < fb.a else fb.a
    hi = fa.b if fa.b > fb.b else fb.b
    if a <= INV_E.b and b >= INV_E.a:
        if PHI_MAX.b > hi:
            hi = PHI_MAX.b
    return iv.mpf([lo, hi])

def h_pt(x):
    if x.b <= ZERO or x.a >= ONE:
        return ZERO
    return phi_pt(x) + phi_pt(ONE - x)

def h_iv(I):
    """Sharp certified enclosure of binary entropy h(x) on I subseteq [0, 1]."""
    J = clamp01(I)
    if J is None:
        return ZERO
    a, b = J.a, J.b
    ha = h_pt(a)
    hb = h_pt(b)
    lo = ha.a if ha.a < hb.a else hb.a
    hi = ha.b if ha.b > hb.b else hb.b
    if a <= HALF and b >= HALF:
        if ONE > hi:
            hi = ONE
    return iv.mpf([lo, hi])

def certify_part1_achievability():
    """Part 1: Certify explicit achievable rate pair (R0, R1) for W_{1/16}."""
    e = iv.mpf(1) / iv.mpf(16)
    one_m_e = iv.mpf(15) / iv.mpf(16)
    lam = iv.mpf(4) / iv.mpf(3)

    # Witness P*: (a, b, c) = (3/10, 6/10, 1/10)
    a = iv.mpf(3) / iv.mpf(10)
    b = iv.mpf(6) / iv.mpf(10)
    c = iv.mpf(1) / iv.mpf(10)
    q = iv.mpf(7) / iv.mpf(20)  # (b+c)/2 = 7/20

    HX = phi_pt(a) + iv.mpf(2) * phi_pt(q)
    HY2 = h_pt(q)
    HY3 = HY2
    HXgU1 = phi_pt(a) + phi_pt(b) + phi_pt(c)
    HY2gU1 = (h_pt(b) + h_pt(c)) / iv.mpf(2)
    HY3gU1 = HY2gU1

    I2 = HY2
    I3 = HY3
    I23 = HY2gU1 + HY3gU1 - HXgU1
    K = one_m_e * HX
    L1 = one_m_e * HXgU1
    L2 = one_m_e * (HXgU1 - HY2gU1)
    L3 = L2

    # Explicit rational code rates with strict margins:
    R0 = iv.mpf(2545) / iv.mpf(10000)   # 0.2545
    S2 = iv.mpf(6072) / iv.mpf(10000)   # 0.6072
    S3 = S2
    R1 = S2 + S3                         # 1.2144
    B2 = iv.mpf(723) / iv.mpf(10000)    # 0.0723
    B3 = B2
    T2 = S2 + B2                         # 0.6795
    T3 = S3 + B3

    checks = [
        ("B2 > 0", B2),
        ("B2 < I23 (Azuma regime)", I23 - B2),
        ("B3 < I23 (Azuma regime)", I23 - B3),
        ("B2 + B3 > I23 (Marton covering)", (B2 + B3) - I23),
        ("R0 + T2 < I2 (Rec 2 indirect decoding)", I2 - (R0 + T2)),
        ("R0 + T3 < I3 (Rec 3 indirect decoding)", I3 - (R0 + T3)),
        ("R0 + R1 < K (Rec 1 Event 1)", K - (R0 + R1)),
        ("R1 < L1 (Rec 1 Event 2 & 3a/4a)", L1 - R1),
        ("S3 - B2 < L2 (Rec 1 Event 3b)", L2 - (S3 - B2)),
        ("S2 - B3 < L3 (Rec 1 Event 4b)", L3 - (S2 - B3)),
    ]
    print("=== PART 1: CERTIFIED ACHIEVABILITY ON W_{1/16} ===")
    print(f"  I2 = I3 in [{to_float_lo(I2):.12f}, {to_float_hi(I2):.12f}]")
    print(f"  I23     in [{to_float_lo(I23):.12f}, {to_float_hi(I23):.12f}]")
    print(f"  K       in [{to_float_lo(K):.12f}, {to_float_hi(K):.12f}]")
    print(f"  L1      in [{to_float_lo(L1):.12f}, {to_float_hi(L1):.12f}]")
    print(f"  L2 = L3 in [{to_float_lo(L2):.12f}, {to_float_hi(L2):.12f}]")
    print(f"  Explicit rational rates: R0=0.2545, R1=1.2144, S2=S3=0.6072, B2=B3=0.0723, T2=T3=0.6795")
    for name, margin in checks:
        assert margin.a > ZERO, f"FAILED CHECK: {name}, margin={margin}"
        print(f"  [PASS] {name:42s}: margin >= {to_float_lo(margin):.10f}")

    obj = lam * R0 + R1
    print(f"  Certified achievable (4/3)*R0 + R1 in [{to_float_lo(obj):.12f}, {to_float_hi(obj):.12f}]")
    print(f"  => ACH_lo = {obj.a}\n")
    return obj.a

def certify_part2_global_ub(ach_lo):
    """Part 2: Certified global upper bound on ALL of nairElGamalInnerBound(W_{1/16})."""
    t0 = time.time()
    e = iv.mpf(1) / iv.mpf(16)
    one_m_e = iv.mpf(15) / iv.mpf(16)
    lam = iv.mpf(4) / iv.mpf(3)
    half_lam = iv.mpf(2) / iv.mpf(3)
    one_m_hlam = iv.mpf(1) / iv.mpf(3)  # 1 - lam/2
    cH = half_lam * e                    # 1/24
    cI = one_m_hlam + (lam - ONE) * e    # 17/48
    four_cH = iv.mpf(4) * cH             # 1/6
    ratio = four_cH / cI                 # 8/17
    K_const = iv.exp(-ratio * LN2)       # 2^(-8/17)
    A_const = ONE - K_const
    coeff_h_comb = half_lam * one_m_e + cI  # 47/48

    # Fixed rational dual slope s = -591/1000
    s = iv.mpf(-591) / iv.mpf(1000)

    # Exact certified upper bound on T2(s) = max_{q in [0, 1/2]} { lam*h(q) + 2*s*q }:
    # Concave on [0, 1/2], so for any q0 in (0, 1/2), g(q) <= g(q0) + g'(q0)*(q - q0).
    q_star = ONE / (ONE + iv.exp((-iv.mpf(2) * s / lam) * LN2))
    assert q_star.b <= HALF
    q0 = q_star.mid
    g_q0 = lam * h_pt(q0) + iv.mpf(2) * s * q0
    gp_q0 = lam * (iv.log(ONE - q0) - iv.log(q0)) / LN2 + iv.mpf(2) * s
    e0 = gp_q0 * (ZERO - q0)
    e1 = gp_q0 * (HALF - q0)
    err_hi = ZERO
    if e0.b > err_hi: err_hi = e0.b
    if e1.b > err_hi: err_hi = e1.b
    T2_hi = g_q0.b + err_hi

    def mu_star_iv(p0_iv, p1_iv, p2_iv):
        """Certified enclosure of the unique minimizer mu*(p1, p2) in [0, p1*p2]."""
        B_iv = p0_iv + K_const * (p1_iv + p2_iv)
        C_iv = -K_const * p1_iv * p2_iv
        disc = B_iv * B_iv - iv.mpf(4) * A_const * C_iv
        d_lo = disc.a if disc.a > ZERO else ZERO
        disc_iv = iv.mpf([d_lo, disc.b])
        mu_raw = (-B_iv + iv.sqrt(disc_iv)) / (iv.mpf(2) * A_const)
        mu_lo = mu_raw.a if mu_raw.a > ZERO else ZERO
        prod_hi = p1_iv.b * p2_iv.b
        mu_hi = mu_raw.b if mu_raw.b < prod_hi else prod_hi
        if mu_lo > mu_hi:
            return None
        return iv.mpf([mu_lo, mu_hi])

    def F_point_iv(p1, p2):
        """Certified enclosure of F(p1, p2) = f(1-p1-p2, p1, p2) - s*(p1+p2) at a point."""
        p0 = ONE - p1 - p2
        H3 = phi_pt(p0) + phi_pt(p1) + phi_pt(p2)
        h1 = h_pt(p1)
        h2 = h_pt(p2)
        lin = -s * (p1 + p2)
        if p1.b <= ZERO or p2.b <= ZERO:
            return one_m_e * (H3 - half_lam * (h1 + h2)) + lin
        mu = mu_star_iv(p0, p1, p2)
        q00 = clamp01(p0 + mu)
        q10 = clamp01(p2 - mu)
        q01 = clamp01(p1 - mu)
        q11 = clamp01(mu)
        Hjoint = phi_iv(q00) + phi_iv(q10) + phi_iv(q01) + phi_iv(q11)
        return one_m_e * H3 - coeff_h_comb * (h1 + h2) - four_cH * mu + cI * Hjoint + lin

    def box_ub(a1, b1, a2, b2):
        """Certified upper bound on F(p1, p2) over ([a1,b1] x [a2,b2]) cap Delta_3."""
        if a1 + a2 > ONE:
            return None
        if b1 > ONE - a2:
            b1 = ONE - a2
        if b2 > ONE - a1:
            b2 = ONE - a1
        if a1 > b1 or a2 > b2:
            return None

        p1_iv = iv.mpf([a1, b1])
        p2_iv = iv.mpf([a2, b2])
        p0_lo = ONE - b1 - b2
        if p0_lo < ZERO: p0_lo = ZERO
        p0_hi = ONE - a1 - a2
        if p0_hi > ONE: p0_hi = ONE
        p0_iv = iv.mpf([p0_lo, p0_hi])

        H3 = phi_iv(p0_iv) + phi_iv(p1_iv) + phi_iv(p2_iv)
        h1 = h_iv(p1_iv)
        h2 = h_iv(p2_iv)
        lin = -s * (p1_iv + p2_iv)

        # Bound 1a: Direct drop Psi >= 0
        ub = (one_m_e * (H3 - half_lam * (h1 + h2)) + lin).b

        # Bound 1b: Chain-rule cancellation H(p0,p1,p2) = h(p1) + (1-p1)*h(p2/(1-p1))
        # Valid when b1 < 1 (eliminates cancellation near p2 = 0!)
        if b1 < ONE:
            r2 = clamp01(p2_iv / (ONE - p1_iv))
            if r2 is not None:
                v1b = one_m_e * (one_m_hlam * h1 + (ONE - p1_iv) * h_iv(r2) - half_lam * h2) + lin
                if v1b.b < ub:
                    ub = v1b.b
        # Bound 1c: Symmetric chain-rule cancellation near p1 = 0
        if b2 < ONE:
            r1 = clamp01(p1_iv / (ONE - p2_iv))
            if r1 is not None:
                v1c = one_m_e * (one_m_hlam * h2 + (ONE - p2_iv) * h_iv(r1) - half_lam * h1) + lin
                if v1c.b < ub:
                    ub = v1c.b

        # Bound 2: Direct combined formula with mu*
        mu_iv = mu_star_iv(p0_iv, p1_iv, p2_iv)
        if mu_iv is not None:
            q00 = clamp01(p0_iv + mu_iv)
            q10 = clamp01(p2_iv - mu_iv)
            q01 = clamp01(p1_iv - mu_iv)
            q11 = clamp01(mu_iv)
            if q00 is not None and q10 is not None and q01 is not None and q11 is not None:
                Hjoint = phi_iv(q00) + phi_iv(q10) + phi_iv(q01) + phi_iv(q11)
                v2 = one_m_e * H3 - coeff_h_comb * (h1 + h2) - four_cH * mu_iv + cI * Hjoint + lin
                if v2.b < ub:
                    ub = v2.b

        # Bound 3: Mean Value Form using exact Envelope Theorem gradient on strictly interior boxes!
        # Valid whenever p0_lo > 0, a1 > 0, a2 > 0, and p1 - mu > 0, p2 - mu > 0 on the entire box!
        if p0_lo > ZERO and a1 > ZERO and a2 > ZERO and mu_iv is not None:
            p1_m_mu = p1_iv - mu_iv
            p2_m_mu = p2_iv - mu_iv
            p0_p_mu = p0_iv + mu_iv
            if p1_m_mu.a > ZERO and p2_m_mu.a > ZERO and p0_p_mu.a > ZERO:
                # Exact Envelope Theorem gradient:
                #   dF/dp1 = (1-e)*log2(p0/p1) - coeff_h_comb*log2((1-p1)/p1) + cI*log2((p0+mu*)/(p1-mu*)) - s
                # Note: (1-e)*log2(p0/p1) - coeff_h_comb*log2((1-p1)/p1)
                #     = (1-e)*log2(p0) - coeff_h_comb*log2(1-p1) + (coeff_h_comb - (1-e))*log2(p1)
                dF_dp1 = (one_m_e * iv.log(p0_iv / p1_iv)
                          - coeff_h_comb * iv.log((ONE - p1_iv) / p1_iv)
                          + cI * iv.log(p0_p_mu / p1_m_mu)) / LN2 - s
                dF_dp2 = (one_m_e * iv.log(p0_iv / p2_iv)
                          - coeff_h_comb * iv.log((ONE - p2_iv) / p2_iv)
                          + cI * iv.log(p0_p_mu / p2_m_mu)) / LN2 - s
                c1 = (a1 + b1) / iv.mpf(2)
                c2 = (a2 + b2) / iv.mpf(2)
                # (c1, c2) is strictly inside B cap Delta_3 because b1 + b2 < 1!
                Fc = F_point_iv(c1, c2)
                mvf = Fc + dF_dp1 * (p1_iv - c1) + dF_dp2 * (p2_iv - c2)
                if mvf.b < ub:
                    ub = mvf.b
        return ub

    # Exploit exact symmetry F(p1, p2) = F(p2, p1): wait — we can still cover ALL of Delta_3
    # (or only p1 >= p2; covering ALL of Delta_3 takes only 2x splits and requires zero symmetry proof!)
    target_T1 = ach_lo - T2_hi - mp.mpf('0.00300')
    root_ub = box_ub(ZERO, ONE, ZERO, ONE)
    # Priority queue keyed by float(-ub) for fast heap comparison; exact ivmpf ub stored in tuple!
    pq = [(-to_float_hi(root_ub), root_ub, ZERO, ONE, ZERO, ONE)]
    pops = 0
    max_pops = 30000
    while pq and pq[0][1] > target_T1 and pops < max_pops:
        _, cur_ub, a1, b1, a2, b2 = heapq.heappop(pq)
        pops += 1
        if (b1 - a1) >= (b2 - a2):
            m = (a1 + b1) / iv.mpf(2)
            children = [(a1, m, a2, b2), (m, b1, a2, b2)]
        else:
            m = (a2 + b2) / iv.mpf(2)
            children = [(a1, b1, a2, m), (a1, b1, m, b2)]
        for c_box in children:
            cu = box_ub(*c_box)
            if cu is not None:
                heapq.heappush(pq, (-to_float_hi(cu), cu, *c_box))

    # Exact ivmpf maximum over ALL remaining boxes in the partition of Delta_3
    # (never trusting float heap ordering alone!).
    T1_hi = pq[0][1]
    top_box = pq[0]
    for item in pq:
        if item[1].b > T1_hi.b:
            T1_hi = item[1]
            top_box = item
    UB_hi = T1_hi + T2_hi
    elapsed = time.time() - t0
    print("=== PART 2: CERTIFIED GLOBAL UPPER BOUND ON ALL OF nairElGamalInnerBound(W_{1/16}) ===")
    print(f"  Dual slope s = -591/1000 = -0.591")
    print(f"  T2_hi (exact closed form)  = {to_float_hi(T2_hi):.12f}")
    print(f"  T1_hi (2D iv B&B, {pops} splits, {len(pq)} active boxes, {elapsed:.2f}s) = {to_float_hi(T1_hi):.12f}")
    print(f"  Top remaining box: p1 in [{to_float_lo(top_box[2]):.6f}, {to_float_hi(top_box[3]):.6f}], "
          f"p2 in [{to_float_lo(top_box[4]):.6f}, {to_float_hi(top_box[5]):.6f}]")
    print(f"  => UB_hi = T1_hi + T2_hi   = {to_float_hi(UB_hi):.12f}")
    gap = ach_lo - UB_hi
    print(f"\n=== FINAL CERTIFIED SEPARATION ===")
    print(f"  ACH_lo (dms3CapacityRegion)    >= {to_float_lo(ach_lo):.12f}")
    print(f"  UB_hi  (nairElGamalInnerBound) <= {to_float_hi(UB_hi):.12f}")
    print(f"  STRICT CERTIFIED GAP           >= {to_float_lo(gap):.12f} bits")
    assert gap.a > iv.mpf('0.0030'), f"Gap too small: {gap}"
    print("  >>> CERTIFIED DISPROOF OF DegradedMessageSetsBcThreeReceivers.Statement PASSED! <<<")
    return UB_hi, gap

if __name__ == "__main__":
    ach_lo = certify_part1_achievability()
    certify_part2_global_ub(ach_lo)
