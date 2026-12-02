r"""
Rigorous interval-arithmetic certificate (mpmath.iv, 100-bit outward rounding)
for the disproof of InfoTheory.Problems.BroadcastChannelThreeReceivers.Statement.

Channel W:
  Input:  X = (X2, X3) in {0, 1}^2  (|X| = 4, NO input cost constraint)
  Output: Y1 = (X2 ^ X3) ^ N1,  N1 ~ Bern(delta1),  delta1 = 3/100
          Y2 = X2 ^ N2,         N2 ~ Bern(delta2),  delta2 = 13/100
          Y3 = X3 ^ N3,         N3 ~ Bern(delta3),  delta3 = 13/100

Coset-code parameter: tau = 1/10.
Weight parameter:     M = 10 (exact integer).

Certifies:
  1. Exact symbolic/rational dual feasibility of the 9-constraint UM dual combination D_M.
  2. Strict coset-code achievability conditions: tau * delta1 < delta2 < tau * delta2,
     and capacity ordering C2 < C1 < 2*C2.
  3. Explicit C^1 concave nondecreasing majorant psi_hat(r) on [0, inf) satisfying:
       (a) h(min(1/2, p + r)) - h(p * delta1) <= psi_hat(r)  for all (p, r) in [0, 1/2]^2,
       (b) psi_hat(t)/C1 + (1 - h(t * delta2))/C2 - 1 <= eta1  for all t in [0, 1/2].
  4. Explicit finite list of linear upper bounds f(t) <= alpha_k + beta_k * h(t) (beta_k >= 0)
     for f(t) = (h(t * delta1) - h(delta1))/C1 - h(t * delta2)/C2 on t in [0, 1/2].
  5. Strict negativity of the q2-coefficients in Bounds 1, 2A, and 2B for M = 10.
  6. Global 2D interval-arithmetic certificate on (a, x3) in [0, 1/2]^2:
       min(B1(a, x3), B2A(a, x3), B2B(a, x3)) <= U_cert < L_coset,
     hence for EVERY point (R1, R2, R3) in umRegion(W):
       R1/C1 + M*(R2/C2) + R3/C2 <= (M - 1) + U_cert < (M - 1) + L_coset
                                 <= R1*/C1 + M*(R2*/C2) + R3*/C2,
     proving (R1*, R2*, R3*) in bc3CapacityRegion(W) \ umRegion(W).
"""

import time
from fractions import Fraction
import mpmath as mp
from mpmath import iv

iv.dps = 30  # ~100 bits precision with outward rounding

def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)

LN2 = iv.log(2)

def iv_xlog2x(x):
    """Rigorous enclosure of x * log2(x) for interval x subset [0, 1]."""
    lo = float(x.a)
    hi = float(x.b)
    if hi <= 0.0:
        return iv.mpf(0)
    # x*log2(x) is convex on [0, 1], decreasing on [0, 1/e], increasing on [1/e, 1].
    # Min is at 1/e.
    e_inv = iv.exp(-1)
    def eval_pt(t):
        if t <= 0:
            return iv.mpf(0)
        return t * iv.log(t) / LN2
    a_iv = iv.mpf(x.a)
    b_iv = iv.mpf(x.b)
    va = eval_pt(a_iv)
    vb = eval_pt(b_iv)
    y_hi = max(va.b, vb.b)
    if a_iv.a <= e_inv.b and b_iv.b >= e_inv.a:
        vm = eval_pt(e_inv)
        y_lo = min(va.a, vb.a, vm.a)
    else:
        y_lo = min(va.a, vb.a)
    return iv.mpf([y_lo, y_hi])

def iv_h2(x):
    """Rigorous enclosure of binary entropy h2(x) for interval x subset [0, 1]."""
    # h2(x) is concave, symmetric around 1/2, increasing on [0, 1/2], decreasing on [1/2, 1].
    zero = iv.mpf(0)
    one = iv.mpf(1)
    half = iv_frac(1, 2)
    a = max(zero.a, x.a)
    b = min(one.b, x.b)
    a_iv = iv.mpf(a)
    b_iv = iv.mpf(b)
    def eval_pt(t):
        if t.b <= zero.a or t.a >= one.b:
            return zero
        return -(t * iv.log(t) + (one - t) * iv.log(one - t)) / LN2
    va = eval_pt(a_iv)
    vb = eval_pt(b_iv)
    y_lo = min(va.a, vb.a)
    if a <= half.b and b >= half.a:
        y_hi = one.b
    else:
        y_hi = max(va.b, vb.b)
    return iv.mpf([y_lo, y_hi])

def iv_star(a, b):
    """Binary convolution a * (1 - b) + (1 - a) * b = a + b - 2ab.
    Monotone increasing in a for b in [0, 1/2], and in b for a in [0, 1/2]."""
    half = iv_frac(1, 2)
    zero = iv.mpf(0)
    one = iv.mpf(1)
    if a.b <= half.a and b.b <= half.a and a.a >= zero.b and b.a >= zero.b:
        lo = (iv.mpf(a.a) * (one - iv.mpf(b.a)) + (one - iv.mpf(a.a)) * iv.mpf(b.a)).a
        hi = (iv.mpf(a.b) * (one - iv.mpf(b.b)) + (one - iv.mpf(a.b)) * iv.mpf(b.b)).b
        return iv.mpf([lo, hi])
    return a * (one - b) + (one - a) * b

def iv_min_half(x):
    """Rigorous enclosure of min(1/2, x)."""
    half = iv_frac(1, 2)
    return iv.mpf([min(x.a, half.a), min(x.b, half.b)])

def iv_abs(x):
    if x.a >= 0:
        return x
    if x.b <= 0:
        return -x
    return iv.mpf([0, max(-x.a, x.b)])


def step1_verify_lp_dual_exact():
    """Verify exact dual feasibility of D_M using exact rational arithmetic over (w1, w2, M)."""
    print("=" * 72)
    print("STEP 1: Exact rational verification of UM LP dual feasibility")
    print("=" * 72)
    # Test with symbolic-like exact rational checks at independent basis points
    # Since constraints are linear in (w1, w2, M), checking the exact linear forms
    # in (w1, w2, M) proves it for ALL real w1, w2, M with w2/2 <= w1 <= w2 and M >= 1!
    # Represent each coefficient as (c_w1, c_w2, c_Mw2) -> c_w1*w1 + c_w2*w2 + c_Mw2*(M*w2).
    def add(u, v): return tuple(a + b for a, b in zip(u, v))
    def sub(u, v): return tuple(a - b for a, b in zip(u, v))
    def scale(q, u): return tuple(q * a for a in u)

    ZERO = (Fraction(0), Fraction(0), Fraction(0))
    W1 = (Fraction(1), Fraction(0), Fraction(0))
    W2 = (Fraction(0), Fraction(1), Fraction(0))
    MW2 = (Fraction(0), Fraction(0), Fraction(1))

    alpha = scale(Fraction(1, 2), W2)         # w2 / 2
    beta = sub(W1, alpha)                      # w1 - w2 / 2
    mw2_minus_w2 = sub(MW2, W2)                # (M - 1) * w2
    w2_minus_w1 = sub(W2, W1)                  # w2 - w1

    # 18 variables: K0,K1,K2, Ks0,Ks1,Ks2, L0,L1,L2, S0,S1,S2, T0,T1,T2, Sv0,Sv1,Sv2
    var_names = [
        "K0", "K1", "K2", "Ks0", "Ks1", "Ks2", "L0", "L1", "L2",
        "S0", "S1", "S2", "T0", "T1", "T2", "Sv0", "Sv1", "Sv2"
    ]
    lhs = {v: ZERO for v in var_names}

    def add_term(coeff, vars_list, sign=1):
        c = coeff if sign == 1 else scale(Fraction(-1), coeff)
        for v in vars_list:
            lhs[v] = add(lhs[v], c)

    # Decoding constraints (upper bounds, added with +):
    # Rx1_(7): T0 + Sv0
    add_term(beta, ["T0", "Sv0"], +1)
    # Rx1_(11): K0+K1+K2 + Ks0+L0+S0 + Ks2+L2+S2 + T0+Sv0
    add_term(alpha, ["K0","K1","K2","Ks0","L0","S0","Ks2","L2","S2","T0","Sv0"], +1)
    # Rx2_(7): T1 + Sv1
    add_term(alpha, ["T1", "Sv1"], +1)
    # Rx2_(11): K0+K1+K2 + Ks1+L1+S1 + Ks0+L0+S0 + T1+Sv1 (with coeff alpha + (M-1)*w2)
    add_term(add(alpha, mw2_minus_w2),
             ["K0","K1","K2","Ks1","L1","S1","Ks0","L0","S0","T1","Sv1"], +1)
    # Rx3_(7): T2 + Sv2
    add_term(alpha, ["T2", "Sv2"], +1)
    # Rx3_(10): Ks2+L2+S2 + Ks1+L1+S1 + T2+Sv2
    add_term(alpha, ["Ks2","L2","S2","Ks1","L1","S1","T2","Sv2"], +1)

    # Covering constraints (lower bounds, subtracted with -):
    # Cov6(ALL): Sv0+Sv1+Sv2+S0+S1+S2 (coeff w1)
    add_term(W1, ["Sv0","Sv1","Sv2","S0","S1","S2"], -1)
    # Cov5(V2,V3): Sv1+Sv2+S0+S1+S2 (coeff w2 - w1)
    add_term(w2_minus_w1, ["Sv1","Sv2","S0","S1","S2"], -1)
    # Cov2(U12,U23): S0+S1 (coeff (M - 1)*w2)
    add_term(mw2_minus_w2, ["S0","S1"], -1)

    # Target: w1*(T0+Ks0+L2+K0) + M*w2*(T1+Ks1+L0+K1) + w2*(T2+Ks2+L1+K2)
    target = {v: ZERO for v in var_names}
    for v in ["T0", "Ks0", "L2", "K0"]: target[v] = W1
    for v in ["T1", "Ks1", "L0", "K1"]: target[v] = MW2
    for v in ["T2", "Ks2", "L1", "K2"]: target[v] = W2

    # Check slack = lhs[v] - target[v] is nonnegative whenever w2/2 <= w1 <= w2 and M >= 1!
    # Express slack as a*(w1 - w2/2) + b*(w2 - w1) + c*(M - 1)*w2 + d*w2:
    # Let's check directly: for c0*w1 + c1*w2 + c2*(M*w2)
    #   = c2*(M - 1)*w2 + (c1 + c2)*w2 + c0*w1
    # Since w1 <= w2, if c2 >= 0 and c0*w1 + (c1+c2)*w2 >= 0 for w1 in [w2/2, w2],
    # that holds iff c2 >= 0, (c0/2 + c1 + c2) >= 0, and (c0 + c1 + c2) >= 0!
    for v in var_names:
        s = sub(lhs[v], target[v])
        c0, c1, c2 = s
        ok = (c2 >= 0) and (c0 * Fraction(1, 2) + c1 + c2 >= 0) and (c0 + c1 + c2 >= 0)
        assert ok, f"Dual feasibility FAILED on {v}: slack={s}"
        if s != ZERO:
            print(f"  {v:4s}: slack = ({c0})*w1 + ({c1})*w2 + ({c2})*M*w2  >= 0  [OK]")
        else:
            print(f"  {v:4s}: slack = 0  [EXACT]")
    print("STEP 1 PASSED: All 18 dual inequalities verified symbolically/exactly!\n")


def main():
    t_start = time.time()
    step1_verify_lp_dual_exact()

    print("=" * 72)
    print("STEP 2: Channel parameters, capacities, and coset-code lower bound")
    print("=" * 72)
    d1_f = Fraction(3, 100)
    d2_f = Fraction(13, 100)
    tau_f = Fraction(1, 10)
    M_int = 10

    tau_star_d1_f = tau_f * (1 - d1_f) + (1 - tau_f) * d1_f
    tau_star_d2_f = tau_f * (1 - d2_f) + (1 - tau_f) * d2_f
    assert tau_star_d1_f < d2_f, "Need tau * d1 < d2"
    assert tau_star_d2_f > d2_f, "Need tau * d2 > d2"
    print(f"  Exact rationals: delta1 = {d1_f}, delta2 = delta3 = {d2_f}, tau = {tau_f}, M = {M_int}")
    print(f"  tau * delta1 = {tau_star_d1_f} < {d2_f} = delta2  [EXACT]")
    print(f"  tau * delta2 = {tau_star_d2_f} > {d2_f} = delta2  [EXACT]")

    d1 = iv_frac(d1_f.numerator, d1_f.denominator)
    d2 = iv_frac(d2_f.numerator, d2_f.denominator)
    tau = iv_frac(tau_f.numerator, tau_f.denominator)
    M = iv.mpf(M_int)

    hd1 = iv_h2(d1)
    hd2 = iv_h2(d2)
    C1 = iv.mpf(1) - hd1
    C2 = iv.mpf(1) - hd2
    assert C2.b < C1.a, "Need C2 < C1"
    assert C1.b < (2 * C2).a, "Need C1 < 2*C2"
    print(f"  C1 = [{float(C1.a):.12f}, {float(C1.b):.12f}]")
    print(f"  C2 = [{float(C2.a):.12f}, {float(C2.b):.12f}]")
    print(f"  Verified C2 < C1 < 2*C2  [OK]")

    R1_c = iv_h2(iv_star(tau, d1)) - hd1
    R2_c = C2
    R3_c = iv.mpf(1) - iv_h2(iv_star(tau, d2))
    J_coset_norm = R1_c / C1 + iv.mpf(1) + R3_c / C2  # equals J_coset - (M - 1)
    print(f"  Coset rates: R1* in [{float(R1_c.a):.10f}, {float(R1_c.b):.10f}]")
    print(f"               R2* in [{float(R2_c.a):.10f}, {float(R2_c.b):.10f}]")
    print(f"               R3* in [{float(R3_c.a):.10f}, {float(R3_c.b):.10f}]")
    print(f"  L_coset = (R1*/C1 + 1 + R3*/C2) >= {float(J_coset_norm.a):.12f}")
    print("STEP 2 PASSED!\n")

    print("=" * 72)
    print("STEP 3: Explicit C^1 concave majorant psi_hat(r) & 2D/1D certificates")
    print("=" * 72)
    # Exact tangency of h(t) - h(d1) from origin is t* = 0.12605879...
    # Pick exact rational t0 = 1261/10000 slightly ABOVE tangency so c0 > 0!
    t0_f = Fraction(1261, 10000)
    t0 = iv_frac(t0_f.numerator, t0_f.denominator)
    L1 = iv.log((iv.mpf(1) - t0) / t0) / LN2  # h'(t0)
    c0 = (iv_h2(t0) - hd1) - L1 * t0
    eps0 = iv_frac(1, 1000)  # +1e-3 strict slack for fast 2D interval verification
    assert c0.a > 0, f"Need c0 > 0, got [{c0.a}, {c0.b}]"
    assert L1.a > 0, "Need L1 > 0"
    print(f"  t0 = {t0_f}, L1 = h'(t0) in [{float(L1.a):.10f}, {float(L1.b):.10f}]")
    print(f"  c0 = (h(t0)-h(d1)) - L1*t0 in [{float(c0.a):.10f}, {float(c0.b):.10f}] > 0  [OK]")
    print(f"  Adding strict slack eps0 = 1/1000 -> psi_hat(r) is C^1, concave, nondecreasing on [0, inf)")

    def iv_psi_hat(r):
        """Rigorous enclosure of psi_hat(r) for interval r subset [0, 1/2].
        psi_hat is increasing on [0, 1/2], so min at r.a, max at r.b."""
        def eval_pt(x):
            if x.b <= t0.a:
                return c0 + eps0 + L1 * x
            elif x.a >= t0.b:
                return iv_h2(x) - hd1 + eps0
            else:
                # straddles t0; both formulas are concave and agree in value & slope at t0
                # since h(x)-h(d1) <= c0 + L1*x everywhere, max is c0+eps0+L1*x, min is h(x)-hd1+eps0
                v1 = c0 + eps0 + L1 * x
                v2 = iv_h2(x) - hd1 + eps0
                return iv.mpf([v2.a, v1.b])
        va = eval_pt(iv.mpf(r.a))
        vb = eval_pt(iv.mpf(r.b))
        return iv.mpf([va.a, vb.b])

    # Step 3a: Certify h(min(1/2, p+r)) - h(p*d1) <= psi_hat(r) on (p, r) in [0, 1/2]^2
    # Adaptive 2D interval bisection!
    stack = [(Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2))]
    leaves_3a = 0
    max_margin_3a = -1e9
    while stack:
        p0, p1, r0, r1 = stack.pop()
        P = iv.mpf([iv_frac(p0.numerator, p0.denominator).a, iv_frac(p1.numerator, p1.denominator).b])
        R = iv.mpf([iv_frac(r0.numerator, r0.denominator).a, iv_frac(r1.numerator, r1.denominator).b])
        lhs_iv = iv_h2(iv_min_half(P + R)) - iv_h2(iv_star(P, d1))
        rhs_iv = iv_psi_hat(R)
        diff = lhs_iv - rhs_iv
        if diff.b <= 0:
            leaves_3a += 1
            if float(diff.b) > max_margin_3a:
                max_margin_3a = float(diff.b)
        else:
            assert p1 - p0 > Fraction(1, 10**6) or r1 - r0 > Fraction(1, 10**6), \
                f"3a failed to certify on [{p0},{p1}] x [{r0},{r1}]: diff=[{diff.a},{diff.b}]"
            if (p1 - p0) >= (r1 - r0):
                pm = (p0 + p1) / 2
                stack.append((p0, pm, r0, r1))
                stack.append((pm, p1, r0, r1))
            else:
                rm = (r0 + r1) / 2
                stack.append((p0, p1, r0, rm))
                stack.append((p0, p1, rm, r1))
    print(f"  STEP 3a PASSED: h(min(1/2,p+r)) - h(p*d1) <= psi_hat(r) on [0,1/2]^2 "
          f"({leaves_3a} boxes, max upper bound = {max_margin_3a:.3e} <= 0)")

    # Step 3b: Certify max_{t in [0, 1/2]} [ psi_hat(t)/C1 + (1 - h(t*d2))/C2 - 1 ] <= eta1
    eta1_f = Fraction(2, 1000)  # 0.002 (note: true max is ~(c0+eps0)/C1 ~ 0.00025!)
    eta1 = iv_frac(eta1_f.numerator, eta1_f.denominator)
    stack_3b = [(Fraction(0), Fraction(1, 2))]
    leaves_3b = 0
    max_3b = -1e9
    while stack_3b:
        t_lo, t_hi = stack_3b.pop()
        T = iv.mpf([iv_frac(t_lo.numerator, t_lo.denominator).a,
                    iv_frac(t_hi.numerator, t_hi.denominator).b])
        val = iv_psi_hat(T) / C1 + (iv.mpf(1) - iv_h2(iv_star(T, d2))) / C2 - iv.mpf(1)
        if val.b <= eta1.a:
            leaves_3b += 1
            if float(val.b) > max_3b:
                max_3b = float(val.b)
        else:
            assert t_hi - t_lo > Fraction(1, 10**7), f"3b failed at [{t_lo}, {t_hi}]"
            tm = (t_lo + t_hi) / 2
            stack_3b.append((t_lo, tm))
            stack_3b.append((tm, t_hi))
    print(f"  STEP 3b PASSED: psi_hat(t)/C1 + (1-h(t*d2))/C2 - 1 <= {float(eta1.a):.6f} "
          f"({leaves_3b} intervals, max upper bound = {max_3b:.6f})\n")

    print("=" * 72)
    print("STEP 4: Explicit linear upper bounds on f(t) = (h(t*d1)-h(d1))/C1 - h(t*d2)/C2")
    print("=" * 72)
    # Build explicit list of linear upper bounds f(t) <= alpha_k + beta_k * h(t) with beta_k >= 0!
    # At t=0: f(0) = -h(d2)/C2 ~ -1.25937; max f(t) ~ -1.21902 (around t ~ 0.095).
    # Choose 4 slopes beta_k >= 0 and compute rigorous upper-bound intercepts alpha_k!
    betas_f = [Fraction(0), Fraction(1, 20), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)]
    lines = []
    for bk_f in betas_f:
        bk = iv_frac(bk_f.numerator, bk_f.denominator)
        # Find rigorous upper bound on max_{t in [0, 1/2]} [ f(t) - bk * h(t) ] on a 1024-grid
        n_grid = 1024
        ak_hi = -1e9
        for i in range(n_grid):
            a_f = Fraction(i, 2 * n_grid)
            b_f = Fraction(i + 1, 2 * n_grid)
            T = iv.mpf([iv_frac(a_f.numerator, a_f.denominator).a,
                        iv_frac(b_f.numerator, b_f.denominator).b])
            v = (iv_h2(iv_star(T, d1)) - hd1) / C1 - iv_h2(iv_star(T, d2)) / C2 - bk * iv_h2(T)
            if float(v.b) > ak_hi:
                ak_hi = float(v.b)
        # Round ak_hi UP to a clean rational (e.g. ceiling at 10^-5)
        ak_num = int(mp.ceil(mp.mpf(ak_hi) * 100000)) + 1
        ak_f = Fraction(ak_num, 100000)
        ak = iv_frac(ak_f.numerator, ak_f.denominator)
        # Independently CERTIFY f(t) - bk*h(t) <= ak on ALL of [0, 1/2] with adaptive bisection!
        st = [(Fraction(0), Fraction(1, 2))]
        cnt = 0
        while st:
            lo_f, hi_f = st.pop()
            T = iv.mpf([iv_frac(lo_f.numerator, lo_f.denominator).a,
                        iv_frac(hi_f.numerator, hi_f.denominator).b])
            v = (iv_h2(iv_star(T, d1)) - hd1) / C1 - iv_h2(iv_star(T, d2)) / C2 - bk * iv_h2(T)
            if v.b <= ak.a:
                cnt += 1
            else:
                assert hi_f - lo_f > Fraction(1, 10**6), f"Line cert failed for beta={bk_f}"
                mid = (lo_f + hi_f) / 2
                st.append((lo_f, mid))
                st.append((mid, hi_f))
        lines.append((ak, bk, ak_f, bk_f))
        print(f"  Certified f(t) <= {float(ak_f):.5f} + ({bk_f}) * h(t) on [0, 1/2]  ({cnt} intervals) [OK]")
    print("STEP 4 PASSED!\n")

    print("=" * 72)
    print("STEP 5: Strict negativity of q2-coefficients for M = 10")
    print("=" * 72)
    L2 = (iv.mpf(1) - 2 * d2) * iv.log((iv.mpf(1) - d2) / d2) / LN2
    L1pp = (iv.mpf(1) - 2 * d1) * iv.log((iv.mpf(1) - d1) / d1) / LN2
    q2_coeff_B1 = L1 / C1 + L2 / (2 * C2) - 2 * M
    q2_coeff_B2 = (iv.mpf(1) / C1 + iv.mpf(1) / (2 * C2)) * L1pp + L2 / (2 * C2) - 2 * M
    print(f"  L1   in [{float(L1.a):.6f}, {float(L1.b):.6f}]")
    print(f"  L2   in [{float(L2.a):.6f}, {float(L2.b):.6f}]")
    print(f"  L1'' in [{float(L1pp.a):.6f}, {float(L1pp.b):.6f}]")
    print(f"  Bound 1  q2-coeff in [{float(q2_coeff_B1.a):.6f}, {float(q2_coeff_B1.b):.6f}] < 0")
    print(f"  Bound 2  q2-coeff in [{float(q2_coeff_B2.a):.6f}, {float(q2_coeff_B2.b):.6f}] < 0")
    assert q2_coeff_B1.b < 0, "Bound 1 q2-coeff not negative!"
    assert q2_coeff_B2.b < 0, "Bound 2 q2-coeff not negative!"
    print("STEP 5 PASSED!\n")

    print("=" * 72)
    print("STEP 6: Global 2D interval certificate on (a, x3) in [0, 1/2]^2")
    print("=" * 72)
    # Target upper bound U_cert strictly below J_coset_norm.a (~2.0403):
    U_cert_f = Fraction(2028, 1000)  # 2.028 < 2.0403 (huge margin > 0.012!)
    U_cert = iv_frac(U_cert_f.numerator, U_cert_f.denominator)
    assert U_cert.b < J_coset_norm.a, "U_cert must be strictly below L_coset!"

    base = iv.mpf(1) + C1 / (2 * C2)

    stack_6 = [(Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2))]
    leaves_6 = 0
    max_6 = -1e9
    counts_by_bound = [0, 0, 0]  # B1, B2A, B2B

    while stack_6:
        a0, a1, x0, x1 = stack_6.pop()
        A = iv.mpf([iv_frac(a0.numerator, a0.denominator).a, iv_frac(a1.numerator, a1.denominator).b])
        X = iv.mpf([iv_frac(x0.numerator, x0.denominator).a, iv_frac(x1.numerator, x1.denominator).b])

        ha = iv_h2(A)
        ha_d2 = iv_h2(iv_star(A, d2))
        hx = iv_h2(X)
        hx_d2 = iv_h2(iv_star(X, d2))
        hx_d1 = iv_h2(iv_star(X, d1))

        # Bound 1:
        B1 = (iv.mpf(2) + (iv.mpf(1) - ha) / C1
              - (iv.mpf(1) - ha_d2) / (2 * C2)
              - (iv.mpf(1) - hx_d2) / (2 * C2)
              + eta1)

        # F_env(X) = min_k (ak + bk * hx) -> rigorous mpf upper bound (no float conversion!)
        f_env_hi = min((ak + bk * hx).b for (ak, bk, _, _) in lines)
        f_env_iv = iv.mpf([f_env_hi, f_env_hi])

        # Bound 2A:
        B2A = (base + (ha_d2 - hd2) / (2 * C2)
               + (hx_d2 - hx_d1 + hd1 + hd2) / (2 * C2)
               + f_env_iv)

        # Bound 2B:
        h_diff_d1 = iv_h2(iv_star(iv_abs(A - X), d1))
        B2B = (base + (ha_d2 - hd2) / (2 * C2)
               - (h_diff_d1 - hd1) / (2 * C2)
               + (hx_d2 + hd2) / (2 * C2)
               + f_env_iv)

        ub_list = [B1.b, B2A.b, B2B.b]
        best_idx = min(range(3), key=lambda k: ub_list[k])
        best_ub = ub_list[best_idx]

        if best_ub <= U_cert.a:
            leaves_6 += 1
            counts_by_bound[best_idx] += 1
            if float(best_ub) > max_6:
                max_6 = float(best_ub)
        else:
            assert a1 - a0 > Fraction(1, 10**6) or x1 - x0 > Fraction(1, 10**6), \
                f"Step 6 failed at A=[{a0},{a1}], X=[{x0},{x1}]: ubs={ub_list}"
            if (a1 - a0) >= (x1 - x0):
                am = (a0 + a1) / 2
                stack_6.append((a0, am, x0, x1))
                stack_6.append((am, a1, x0, x1))
            else:
                xm = (x0 + x1) / 2
                stack_6.append((a0, a1, x0, xm))
                stack_6.append((a0, a1, xm, x1))

    elapsed = time.time() - t_start
    print(f"  STEP 6 PASSED: All {leaves_6} boxes cover [0, 1/2]^2 with")
    print(f"    max box upper bound = {max_6:.10f} <= U_cert = {float(U_cert.b):.10f}")
    print(f"    leaves certified by [B1, B2A, B2B] = {counts_by_bound}")
    print()
    print("=" * 72)
    print("FINAL CERTIFIED SEPARATION (M = 10, delta1 = 3/100, delta2 = delta3 = 13/100, tau = 1/10)")
    print("=" * 72)
    um_total_ub = (M_int - 1) + float(U_cert.b)
    coset_total_lb = (M_int - 1) + float(J_coset_norm.a)
    print(f"  sup_{'{umRegion(W)}'}  (R1/C1 + 10*R2/C2 + R3/C2) <= {um_total_ub:.10f}")
    print(f"  Coset point      (R1*/C1 + 10*R2*/C2 + R3*/C2) >= {coset_total_lb:.10f}")
    print(f"  CERTIFIED STRICT GAP                           >= {coset_total_lb - um_total_ub:.10f}  (> 0!)")
    print(f"  Total certification time: {elapsed:.2f} s")

if __name__ == "__main__":
    main()
