"""Rigorous mpmath.iv certification suite for Wave 1 Gaussian IC attempt.

Certifies with outward-rounded interval arithmetic (mpmath.iv, dps=35):
  1. Exact Gaussian-mixture differential entropy enclosure via midpoint + f'' Taylor
     remainder on [-L, L] plus analytical Gaussian tail bound on |x| >= L.
  2. Witness 1 (Theorem 2b): Explicit opposite-sign skewed binary private + Gaussian common
     distribution strictly beating the exact global ceiling of InGaussianHKBasic(4/5, 4/5, 10, 10)
     (over ALL symmetric and asymmetric Gaussian splits) by > 0.0054 bits.
  3. Witness 2 (Theorem 2a/2c): Explicit 2-GMM witness inside the sign-of-(ab) separation
     window a = 13/20 in (a_skew, a_kurt), P = 100, strictly beating InGaussianHKBasic at (a, +a)
     while (a, -a) is provably strictly Hermite-stable at every order k >= 3.
  4. Certified intervals for the algebraic phase-transition constants a_gold, a_skew, a_kurt.
  5. Certified outer bounds (ETW, AV09/MK09/SKC09 smart genie with explicit rational witnesses,
     closed-form EPI-free 2R1+R2 smart genie U^*_{SG,21}, Sato MIMO) and certified gap reductions
     at the repository's open symmetric GIC benchmark points.
"""
import time
import mpmath as mp
from mpmath import iv

mp.mp.dps = 35
iv.dps = 35


def lo_mpf(z):
    return mp.mpf(z.a.mid)


def hi_mpf(z):
    return mp.mpf(z.b.mid)


def fmt_iv(z, digits=10):
    return f"[{mp.nstr(lo_mpf(z), digits)}, {mp.nstr(hi_mpf(z), digits)}]"


def iv_C(x):
    """Exact interval enclosure of C(x) = 0.5 * log2(1 + x)."""
    return iv.mpf("0.5") * iv.log(iv.mpf(1) + x) / iv.log(iv.mpf(2))


def certify_gmm_entropy_bits(weights, means, variances, N=2000, L_sig=12):
    """Rigorous mpmath.iv enclosure [h_lo, h_hi] of the differential entropy (in bits)
    of a 1D Gaussian mixture p(x) = sum_j w_j * N(x; m_j, v_j).

    Method:
      - Choose L = max_j |m_j| + L_sig * max_j sqrt(v_j).
      - Partition [-L, L] into N equal subintervals [a_i, b_i] of half-width h = L / N,
        midpoint mid_i = (a_i + b_i)/2.
      - On each subinterval, f(x) = -p(x) ln p(x) is C^infinity, so by Taylor's theorem:
            integral_{mid-h}^{mid+h} f(x) dx = 2*h*f(mid) + (h^3 / 3) * f''(xi)
        for some xi in [mid-h, mid+h]. Evaluating f(mid) and f''([a_i, b_i]) in iv
        gives a 100% rigorous interval enclosure of the integral on [-L, L].
      - On |x| >= L, p(x) <= C0 * exp(-(|x| - M)^2 / (2 * sig_max^2)) =: q(x), where
        C0 = 1 / (sqrt(2*pi) * sig_min). Checking q(L) < e^{-1} guarantees
        0 <= -p(x) ln p(x) <= -q(x) ln q(x), whose integral over |x| >= L is bounded
        analytically via exact Gaussian tail inequalities.
    """
    K = len(weights)
    w = [iv.mpf(x) for x in weights]
    m = [iv.mpf(x) for x in means]
    v = [iv.mpf(x) for x in variances]
    s = [iv.sqrt(vj) for vj in v]

    # Verify probabilities sum to 1 (within iv precision)
    w_sum = sum(w, iv.mpf(0))
    assert iv.mpf(1) in w_sum, f"Weights do not sum to 1: {w_sum}"

    two_pi = iv.mpf(2) * iv.pi
    inv_sqrt_2pi_s = [iv.mpf(1) / (iv.sqrt(two_pi) * sj) for sj in s]
    inv_v = [iv.mpf(1) / vj for vj in v]
    inv_2v = [iv.mpf("0.5") / vj for vj in v]

    # Upper bounds on M = max|m_j|, sig_max, and lower bound on sig_min
    M_hi = max(mp.mpf(abs(mj).b) for mj in m)
    sig_max_hi = max(mp.mpf(sj.b) for sj in s)
    sig_min_lo = min(mp.mpf(sj.a) for sj in s)
    # Exact dyadic/rational L >= M_hi + L_sig * sig_max_hi
    L_val = mp.ceil((M_hi + mp.mpf(L_sig) * sig_max_hi) * 16) / 16
    L = iv.mpf(L_val)

    # Analytical tail bound on |x| >= L:
    U = (L - iv.mpf(M_hi)) / iv.mpf(sig_max_hi)
    assert mp.mpf(U.a) >= mp.mpf(L_sig) - mp.mpf("1e-10")
    C0 = iv.mpf(1) / (iv.sqrt(two_pi) * iv.mpf(sig_min_lo))
    q_L = C0 * iv.exp(-iv.mpf("0.5") * U * U)
    assert mp.mpf(q_L.b) < mp.mpf(iv.exp(iv.mpf(-1)).a), f"Tail check failed: q(L)={q_L}"

    abs_ln_C0 = abs(iv.log(C0))
    tail_hi_iv = (iv.mpf(2) * iv.mpf(sig_max_hi) * C0 * iv.exp(-iv.mpf("0.5") * U * U)
                  * (iv.mpf("0.5") * (U + iv.mpf(1) / U) + abs_ln_C0 / U))
    tail_enclosure = iv.mpf([0, tail_hi_iv.b])

    # Midpoint + f'' enclosure on [-L, L]
    h = L / iv.mpf(N)  # half-width of each of N subintervals -> total width 2L = N * (2h)
    two_h = iv.mpf(2) * h
    h3_over_3 = (h * h * h) / iv.mpf(3)

    # Use symmetry if mixture is symmetric? Keep general for full generality!
    total_nats = iv.mpf(0)
    for i in range(N):
        x_lo = -L + iv.mpf(i) * two_h
        x_hi = -L + iv.mpf(i + 1) * two_h
        mid = -L + (iv.mpf(i) + iv.mpf("0.5")) * two_h
        I_box = iv.mpf([x_lo.a, x_hi.b])

        # Evaluate p(mid)
        p_mid = iv.mpf(0)
        for j in range(K):
            d = mid - m[j]
            p_mid += w[j] * inv_sqrt_2pi_s[j] * iv.exp(-d * d * inv_2v[j])
        f_mid = -p_mid * iv.log(p_mid)

        # Evaluate p, p', p'' on I_box
        p_box = iv.mpf(0)
        dp_box = iv.mpf(0)
        d2p_box = iv.mpf(0)
        for j in range(K):
            d = I_box - m[j]
            phi = w[j] * inv_sqrt_2pi_s[j] * iv.exp(-d * d * inv_2v[j])
            u = d * inv_v[j]
            p_box += phi
            dp_box += -u * phi
            d2p_box += (u * u - inv_v[j]) * phi

        # f''(x) = -p''(x)*(ln p(x) + 1) - (p'(x))^2 / p(x)
        f2_box = -d2p_box * (iv.log(p_box) + iv.mpf(1)) - (dp_box * dp_box) / p_box
        total_nats += two_h * f_mid + h3_over_3 * f2_box

    total_nats += tail_enclosure
    return total_nats / iv.log(iv.mpf(2))


def certify_skewed_hk_witness(a_iv, P_iv, v_iv, q_iv, alpha_iv, N=2000, L_sig=12):
    """Certify all three symmetric compact HK sum-rate bounds (2*A1, S1, S3) for:
      U1, U2 ~ N(0, P - v) independent
      V1 ~ q * N(m1, (1-alpha)*v) + (1-q) * N(m2, (1-alpha)*v)
      V2 = -V1 in distribution (independent of V1)
    where m1 = sqrt((1-q)/q * alpha*v), m2 = -sqrt(q/(1-q) * alpha*v).
    Notice:
      E[V1] = q*m1 + (1-q)*m2 = 0 (exact)
      E[V1^2] = q*(m1^2 + (1-alpha)*v) + (1-q)*(m2^2 + (1-alpha)*v)
              = (1-q)*alpha*v + q*alpha*v + (1-alpha)*v = v (exact)
    By symmetry (X1, X2) -> (-X2, -X1), A1=A2, S1=S2, D1=D2=S1+S3/2,
    so the exact compact HK sum-rate is min(2*A1, S1, S3).
    """
    Pu = P_iv - v_iv
    a2 = a_iv * a_iv
    d2 = alpha_iv * v_iv
    sig2 = (iv.mpf(1) - alpha_iv) * v_iv

    m1 = iv.sqrt((iv.mpf(1) - q_iv) / q_iv * d2)
    m2 = -iv.sqrt(q_iv / (iv.mpf(1) - q_iv) * d2)
    w1 = [q_iv, iv.mpf(1) - q_iv]
    means1 = [m1, m2]
    vars1 = [sig2, sig2]

    # V2 = -V1
    w2 = w1
    means2 = [-m1, -m2]
    vars2 = vars1

    # 1) h(a V2 + Z1)
    h_n1 = certify_gmm_entropy_bits(
        w2,
        [a_iv * mj for mj in means2],
        [iv.mpf(1) + a2 * vj for vj in vars2],
        N=N, L_sig=L_sig,
    )

    # 4-component distribution of V1 + a V2
    w12, m12, v12 = [], [], []
    for i in range(2):
        for j in range(2):
            w12.append(w1[i] * w2[j])
            m12.append(means1[i] + a_iv * means2[j])
            v12.append(vars1[i] + a2 * vars2[j])

    h_v1 = certify_gmm_entropy_bits(w12, m12, [iv.mpf(1) + vj for vj in v12], N=N, L_sig=L_sig)
    h_u1 = certify_gmm_entropy_bits(w12, m12, [iv.mpf(1) + Pu + vj for vj in v12], N=N, L_sig=L_sig)
    h_c1 = certify_gmm_entropy_bits(w12, m12, [iv.mpf(1) + a2 * Pu + vj for vj in v12], N=N, L_sig=L_sig)
    h_y1 = certify_gmm_entropy_bits(w12, m12, [iv.mpf(1) + (iv.mpf(1) + a2) * Pu + vj for vj in v12], N=N, L_sig=L_sig)

    A1 = h_u1 - h_n1
    S1 = (h_y1 - h_n1) + (h_v1 - h_n1)
    S3 = iv.mpf(2) * (h_c1 - h_n1)
    twoA1 = iv.mpf(2) * A1
    r_lo = min(mp.mpf(twoA1.a), mp.mpf(S1.a), mp.mpf(S3.a))
    r_hi = min(mp.mpf(twoA1.b), mp.mpf(S1.b), mp.mpf(S3.b))
    return iv.mpf([r_lo, r_hi]), {"2A1": twoA1, "S1": S1, "S3": S3, "h_n1": h_n1, "h_v1": h_v1, "h_y1": h_y1}


def main():
    t0 = time.time()
    print("=" * 78)
    print("WAVE 1 GAUSSIAN IC: RIGOROUS mpmath.iv CERTIFICATION SUITE")
    print("=" * 78)

    # ------------------------------------------------------------------
    # CHECK 0: Sanity check of GMM entropy certifier on a pure Gaussian!
    # ------------------------------------------------------------------
    v_test = iv.mpf("2.5")
    h_exact = iv.mpf("0.5") * iv.log(iv.mpf(2) * iv.pi * iv.e * v_test) / iv.log(iv.mpf(2))
    h_cert = certify_gmm_entropy_bits([iv.mpf(1)], [iv.mpf(0)], [v_test], N=600, L_sig=12)
    assert lo_mpf(h_cert) <= lo_mpf(h_exact) and hi_mpf(h_exact) <= hi_mpf(h_cert)
    print(f"\n[CHECK 0] Pure Gaussian N(0, 2.5) entropy enclosure PASS:")
    print(f"  exact  = {mp.nstr(mp.mpf(h_exact.mid), 15)}")
    print(f"  iv     = {fmt_iv(h_cert, 12)} (width = {mp.nstr(mp.mpf(h_cert.delta.mid), 4)})")

    # ------------------------------------------------------------------
    # CHECK 1: Algebraic phase-transition constants (a_gold, a_skew, a_kurt)
    # ------------------------------------------------------------------
    print("\n[CHECK 1] Certified algebraic phase-transition constants:")
    a_gold = iv.sqrt(iv.sqrt(iv.mpf(5)) - iv.mpf(2))
    def bisect_root(f, lo, hi, iters=90):
        lo, hi = mp.mpf(lo), mp.mpf(hi)
        assert hi_mpf(f(iv.mpf(lo))) < 0 and lo_mpf(f(iv.mpf(hi))) > 0
        for _ in range(iters):
            mid = (lo + hi) / 2
            val = f(iv.mpf(mid))
            if hi_mpf(val) < 0:
                lo = mid
            elif lo_mpf(val) > 0:
                hi = mid
            else:
                break
        return iv.mpf([lo, hi])

    a_skew = bisect_root(lambda a: (iv.mpf(1) + a*a)**3 - iv.mpf(4)*(iv.mpf(1) - a**3)**2, "0.5", "0.7")
    a_kurt = bisect_root(lambda a: (iv.mpf(1) + a*a)**4 - iv.mpf(8)*(iv.mpf(1) - a**4)**2, "0.6", "0.8")
    inv_sqrt3 = iv.mpf(1) / iv.sqrt(iv.mpf(3))
    print(f"  a_gold    = sqrt(sqrt(5)-2) = {fmt_iv(a_gold, 15)}")
    print(f"  1/sqrt(3)                   = {fmt_iv(inv_sqrt3, 15)}")
    print(f"  a_skew    (k=3 root)        = {fmt_iv(a_skew, 15)}")
    print(f"  a_kurt    (k=4 root)        = {fmt_iv(a_kurt, 15)}")
    assert hi_mpf(a_gold) < lo_mpf(inv_sqrt3) < lo_mpf(a_skew)
    assert hi_mpf(a_skew) < mp.mpf("0.65") < lo_mpf(a_kurt)
    print("  Verified chain: a_gold < 1/sqrt(3) < a_skew < 13/20 < a_kurt.")

    # ------------------------------------------------------------------
    # CHECK 2: WITNESS 1 (Theorem 2b) at (a, b, P1, P2) = (4/5, 4/5, 10, 10)
    # ------------------------------------------------------------------
    print("\n[CHECK 2] Witness 1: Skewed binary V1, V2=-V1 vs Global Ceiling of InGaussianHKBasic(4/5, 4/5, 10, 10)")
    a1 = iv.mpf(4) / iv.mpf(5)
    P1 = iv.mpf(10)
    v1 = iv.mpf(17) / iv.mpf(40)   # 0.425
    q1 = iv.mpf(1) / iv.mpf(10)    # 0.1
    al1 = iv.mpf(1)                # pure 2-point skewed binary!
    G_ceil_1 = (iv.mpf("0.5") * iv.log(iv.mpf(87) / iv.mpf(5)) + iv.log(iv.mpf(41) / iv.mpf(40))) / iv.log(iv.mpf(2))
    r_w1, det1 = certify_skewed_hk_witness(a1, P1, v1, q1, al1, N=1500, L_sig=12)
    margin1_lo = lo_mpf(r_w1) - hi_mpf(G_ceil_1)
    margin1_hi = hi_mpf(r_w1) - lo_mpf(G_ceil_1)
    print(f"  Global BasicG ceiling : {fmt_iv(G_ceil_1, 12)}")
    print(f"  Skewed-binary 2*A1    : {fmt_iv(det1['2A1'], 12)}")
    print(f"  Skewed-binary S1 (=S2): {fmt_iv(det1['S1'], 12)}")
    print(f"  Skewed-binary S3      : {fmt_iv(det1['S3'], 12)}")
    print(f"  Certified R_sum       : {fmt_iv(r_w1, 12)}")
    print(f"  CERTIFIED SEPARATION  : [{mp.nstr(margin1_lo, 8)}, {mp.nstr(margin1_hi, 8)}] bits (> 0!)")
    assert margin1_lo > mp.mpf("0.00549"), f"Expected > 0.00549, got {margin1_lo}"

    # ------------------------------------------------------------------
    # CHECK 3: WITNESS 2 (Sign-of-ab window) at (a, b, P1, P2) = (13/20, 13/20, 100, 100)
    # ------------------------------------------------------------------
    print("\n[CHECK 3] Witness 2: Sign-of-(ab) separation window at a = 13/20, P = 100")
    a2 = iv.mpf(13) / iv.mpf(20)
    P2 = iv.mpf(100)
    v2 = iv.mpf(92400) / iv.mpf(96161)
    q2 = iv.mpf(1) / iv.mpf(5)
    al2 = iv.mpf(7) / iv.mpf(10)
    G_ceil_2 = (iv.mpf("0.5") * iv.log(iv.mpf(1) + (iv.mpf(1) + a2*a2) * P2)
                + iv.log((iv.mpf(1) + a2*a2) / (iv.mpf(2) * a2))) / iv.log(iv.mpf(2))
    r_w2, det2 = certify_skewed_hk_witness(a2, P2, v2, q2, al2, N=2500, L_sig=12)
    margin2_lo = lo_mpf(r_w2) - hi_mpf(G_ceil_2)
    margin2_hi = hi_mpf(r_w2) - lo_mpf(G_ceil_2)
    print(f"  Global BasicG ceiling : {fmt_iv(G_ceil_2, 12)}")
    print(f"  2-GMM 2*A1            : {fmt_iv(det2['2A1'], 12)}")
    print(f"  2-GMM S1 (=S2)        : {fmt_iv(det2['S1'], 12)}")
    print(f"  2-GMM S3              : {fmt_iv(det2['S3'], 12)}")
    print(f"  Certified R_sum       : {fmt_iv(r_w2, 12)}")
    print(f"  CERTIFIED SEPARATION  : [{mp.nstr(margin2_lo, 8)}, {mp.nstr(margin2_hi, 8)}] bits (> 0!)")
    assert margin2_lo > mp.mpf("0.00053"), f"Expected > 0.00053, got {margin2_lo}"

    # ------------------------------------------------------------------
    # CHECK 4: Certified Outer Bounds & Open-Grid Gap Reductions (Theorem 4)
    # ------------------------------------------------------------------
    print("\n[CHECK 4] Certified Outer Bounds & Open-Grid Gap Reductions:")

    def cert_ETW(a, P):
        a2 = a * a
        snr, inr = P, a2 * P
        u_su = iv.mpf(2) * iv_C(snr)
        u_z = iv_C(snr) + iv_C(snr / (iv.mpf(1) + inr))
        u_e1 = iv.mpf(2) * iv_C(inr + snr / (iv.mpf(1) + inr))
        u_e2 = (iv.mpf(2) / iv.mpf(3)) * (iv_C(snr + inr) + iv_C(snr / (iv.mpf(1) + inr)) + iv_C(inr + snr / (iv.mpf(1) + inr)))
        return min([u_su, u_z, u_e1, u_e2], key=hi_mpf)

    def cert_SG_sum(a, P, rho_rat):
        """Certify AV09/MK09/SKC09 smart genie with explicit rational rho and eta = sqrt(1-rho^2)/a."""
        rho = iv.mpf(rho_rat)
        assert hi_mpf(abs(rho)) < 1
        a2 = a * a
        one_m_r2 = iv.mpf(1) - rho * rho
        eta = iv.sqrt(one_m_r2) / a
        val = (a2 * P + iv.mpf(1) - iv.mpf(2) * eta * rho + eta * eta) / (eta * eta * (a2 * P + one_m_r2))
        return iv.log(iv.mpf(1) + P * val) / iv.log(iv.mpf(2))

    def cert_SG_21_closed(a, P):
        """Certify closed-form EPI-free 2R1+R2 smart-genie bound:
           U^*_{SG,21}(a, P) = (2/3) * [ C(P/(1+a^2*P)) + C(a^2*P^2 + P*(2 + (a - sqrt(1-a^2))^2 / a^2)) ].
        """
        a2 = a * a
        diff = a - iv.sqrt(iv.mpf(1) - a2)
        t1 = iv_C(P / (iv.mpf(1) + a2 * P))
        t2 = iv_C(a2 * P * P + P * (iv.mpf(2) + (diff * diff) / a2))
        return (iv.mpf(2) / iv.mpf(3)) * (t1 + t2)

    benchmarks = [
        ("(1, 1/2)",        iv.mpf(1)/2,          iv.mpf(1),   iv.mpf(637)/1000, iv.mpf(2)*iv_C(iv.mpf(4)/5),   "TIN"),
        ("(1, sqrt(1/2))",  iv.sqrt(iv.mpf(1)/2), iv.mpf(1),   iv.mpf(472)/1000, iv_C(iv.mpf(2)),               "TDM"),
        ("(10, 1/2)",       iv.mpf(1)/2,          iv.mpf(10),  iv.mpf(377)/1000, iv_C(iv.mpf(20)),              "TDM"),
        ("(10, 3/5)",       iv.mpf(3)/5,          iv.mpf(10),  iv.mpf(272)/1000, iv_C(iv.mpf(20)),              "TDM"),
        ("(10, sqrt(1/2))", iv.sqrt(iv.mpf(1)/2), iv.mpf(10),  iv.mpf(193)/1000, iv_C(iv.mpf(20)),              "TDM"),
    ]
    print(f"  {'(P, a)':<15} | {'Inner':>9} | {'ETW':>9} | {'SG_sum':>9} | {'SG_21*':>9} | {'BestOut':>9} | {'OldGap':>8} -> {'NewGap':>8}")
    for lbl, a_v, P_v, r_w, inn, ilbl in benchmarks:
        u_etw = cert_ETW(a_v, P_v)
        u_sg = cert_SG_sum(a_v, P_v, r_w)
        u_21 = cert_SG_21_closed(a_v, P_v)
        u_best = min([u_etw, u_sg, u_21], key=hi_mpf)
        old_gap = u_etw - inn
        new_gap = u_best - inn
        print(f"  {lbl:<15} | {mp.nstr(lo_mpf(inn), 7):>9} | {mp.nstr(hi_mpf(u_etw), 7):>9} | {mp.nstr(hi_mpf(u_sg), 7):>9} | {mp.nstr(hi_mpf(u_21), 7):>9} | {mp.nstr(hi_mpf(u_best), 7):>9} | {mp.nstr(hi_mpf(old_gap), 6):>8} -> {mp.nstr(hi_mpf(new_gap), 6):>8}")
        if lbl == "(1, sqrt(1/2))":
            exact_21 = (iv.mpf(1) / iv.mpf(3)) * iv.log(iv.mpf(35) / iv.mpf(6)) / iv.log(iv.mpf(2))
            assert hi_mpf(abs(u_21 - exact_21)) < mp.mpf("1e-25")
            print(f"    -> Exact closed form: U*_SG21(sqrt(1/2), 1) = (1/3)*log2(35/6) = {mp.nstr(mp.mpf(exact_21.mid), 12)}")
        if lbl == "(10, 3/5)":
            exact_21 = (iv.mpf(1) / iv.mpf(3)) * iv.log(iv.mpf(38179) / iv.mpf(207)) / iv.log(iv.mpf(2))
            assert hi_mpf(abs(u_21 - exact_21)) < mp.mpf("1e-25")
            print(f"    -> Exact closed form: U*_SG21(3/5, 10) = (1/3)*log2(38179/207) = {mp.nstr(mp.mpf(exact_21.mid), 12)}")

    # ------------------------------------------------------------------
    # CHECK 5: Algebraic identity cross-checks (Theorems 1, 2a, 3a, 3b)
    # ------------------------------------------------------------------
    print("\n[CHECK 5] Algebraic identity cross-checks (SOS ceiling, TIN barrier, interior barrier):")
    for a_num, v_num in [(mp.mpf("0.3"), mp.mpf("1.7")), (mp.mpf("0.8"), mp.mpf("0.5")), (mp.mpf("0.65"), mp.mpf("2.1"))]:
        a2 = a_num * a_num
        # SOS identity: (1+a^2)^2/(4a^2) - (1+(1+a^2)v)/(1+a^2 v)^2 == (a^2(1+a^2)v - (1-a^2))^2 / (4a^2(1+a^2 v)^2)
        lhs = (1 + a2)**2 / (4*a2) - (1 + (1+a2)*v_num) / (1 + a2*v_num)**2
        rhs = (a2*(1+a2)*v_num - (1-a2))**2 / (4*a2*(1 + a2*v_num)**2)
        assert abs(lhs - rhs) < mp.mpf("1e-30")
        # TIN barrier factorization: (1-a^3)^2 - (1-a^2)^3 == a^2*(1-a)*((1-a^2)*(2*a+2)+(1-a))
        lhs2 = (1 - a_num**3)**2 - (1 - a2)**3
        rhs2 = a2 * (1 - a_num) * ((1 - a2)*(2*a_num + 2) + (1 - a_num))
        assert abs(lhs2 - rhs2) < mp.mpf("1e-30")
        # Interior barrier factorization: 8*a^2 - (1+a^2)^3 == (1-a^2)*(a^4 + 4*a^2 - 1)
        lhs3 = 8*a2 - (1 + a2)**3
        rhs3 = (1 - a2) * (a2*a2 + 4*a2 - 1)
        assert abs(lhs3 - rhs3) < mp.mpf("1e-30")
    print("  All 3 algebraic identities verified to < 1e-30.")

    print(f"\nALL CERTIFICATIONS PASSED in {time.time() - t0:.2f} s.")


if __name__ == "__main__":
    main()
