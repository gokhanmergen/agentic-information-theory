"""Rigorous 50-digit mpmath.iv computer-assisted certification of Theorem 2:
Global 3D upper bounds on I(X1, X2; Y) and rho*(DSBS(p), W_Aloha) using ONLY:
  - Lemma 1 (Closed-form Reverse-HC lower bound L_r(a, b) for a+b < 1)
  - Kang-Ulukus maximal correlation bound |c - a*b| <= r*sqrt(a(1-a)b(1-b))
Also certifies:
  - Exact Kang-Ulukus witness lower bound on rho_KU
  - Explicit 2-state (p1, q1)/(q1, p1) Wyner-DB witness proving rho_DB > rho_revHC
    at p = 279/2000, 7/50, 1/5, 1/4 (checking ALL 6 Wyner-DB inequalities!)
  - Explicit CES achievability at rho = 1 for p = 3/25 and p = 123/1000 (proving rho* > 1)
  - Matched-bandwidth impossibility rho* < 1 < rho_DB = rho_KU at p = 279/2000 and p = 7/50.
"""
import mpmath as mp
from mpmath import iv
from fractions import Fraction

mp.mp.dps = 50
iv.dps = 50


def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)


def iv_entr(p):
    """Certified enclosure of -p * log2(p) on an interval p (clamped to [0, 1])."""
    lo = max(mp.mpf(0), mp.mpf(p.a))
    hi = min(mp.mpf(1), mp.mpf(p.b))
    if hi <= 0:
        return iv.mpf(0)
    if lo > hi:
        lo = hi
    inv_e = iv.mpf(1) / iv.exp(iv.mpf(1))
    ln2 = iv.log(iv.mpf(2))

    def eval_pt(t):
        if t <= 0:
            return iv.mpf(0)
        ti = iv.mpf(t)
        return -ti * iv.log(ti) / ln2

    v_lo, v_hi = eval_pt(lo), eval_pt(hi)
    min_val = min(mp.mpf(v_lo.a), mp.mpf(v_hi.a))
    max_val = max(mp.mpf(v_lo.b), mp.mpf(v_hi.b))
    if lo <= mp.mpf(inv_e.b) and hi >= mp.mpf(inv_e.a):
        peak = iv.mpf(1) / (iv.exp(iv.mpf(1)) * ln2)
        max_val = max(max_val, mp.mpf(peak.b))
    return iv.mpf([min_val, max_val])


def iv_h2(p):
    return iv_entr(p) + iv_entr(iv.mpf(1) - p)


def iv_aloha_i12_box(a_iv, b_iv, c_iv):
    q00 = iv.mpf(1) - a_iv - b_iv + c_iv
    q10 = a_iv - c_iv
    q01 = b_iv - c_iv
    q11 = c_iv
    if mp.mpf(q00.b) < 0 or mp.mpf(q10.b) < 0 or mp.mpf(q01.b) < 0 or mp.mpf(q11.b) < 0:
        return None

    def clamp01(x):
        lo = max(mp.mpf(0), mp.mpf(x.a))
        hi = min(mp.mpf(1), mp.mpf(x.b))
        return iv.mpf([lo, max(lo, hi)])

    q11c = clamp01(q11)
    three = iv.mpf(3)
    py0 = clamp01(iv.mpf(1) - a_iv - b_iv + iv.mpf(4) * c_iv / three)
    py1 = clamp01(a_iv - iv.mpf(2) * c_iv / three)
    py2 = clamp01(b_iv - iv.mpf(2) * c_iv / three)
    log2_3 = iv.log(three) / iv.log(iv.mpf(2))
    hy = iv_entr(py0) + iv_entr(py1) + iv_entr(py2)
    hy_hi = min(mp.mpf(hy.b), mp.mpf(log2_3.b))
    hy_lo = max(mp.mpf(0), mp.mpf(hy.a))
    return iv.mpf([min(hy_lo, hy_hi), hy_hi]) - q11c * log2_3


def iv_L_r(a_pt, b_pt, r_iv):
    a = iv.mpf(a_pt)
    b = iv.mpf(b_pt)
    one = iv.mpf(1)
    x = (one - a) * (one - b) / (a * b)
    m = one / (one - r_iv)
    return (one - a - b) / (iv.power(x, m) - one)


def box_is_infeasible(aL, aU, bL, bU, cL, cU, r_iv, use_revhc=True):
    if 1 - aL - bL + cU < 0:
        return True
    if aU - cL < 0 or bU - cL < 0:
        return True

    def max_t_1mt(lo, hi):
        if lo <= mp.mpf('0.5') <= hi:
            return iv.mpf('0.25')
        v1 = iv.mpf(lo) * (iv.mpf(1) - iv.mpf(lo))
        v2 = iv.mpf(hi) * (iv.mpf(1) - iv.mpf(hi))
        return iv.mpf([min(mp.mpf(v1.a), mp.mpf(v2.a)), max(mp.mpf(v1.b), mp.mpf(v2.b))])

    ku_lo = iv.mpf(aL) * iv.mpf(bL) - r_iv * iv.sqrt(max_t_1mt(aL, aU) * max_t_1mt(bL, bU))
    if cU < mp.mpf(ku_lo.a):
        return True
    ku_hi = iv.mpf(aU) * iv.mpf(bU) + r_iv * iv.sqrt(max_t_1mt(aL, aU) * max_t_1mt(bL, bU))
    if cL > mp.mpf(ku_hi.b):
        return True
    if use_revhc:
        # Lemma 1 on cell (1,1) when a+b < 1 (L_r is strictly increasing in a and b)
        if aL > 0 and bL > 0 and aU + bU < 1:
            if cU < mp.mpf(iv_L_r(aL, bL, r_iv).a):
                return True
        # Lemma 1 on opposite cell (0,0) when a+b > 1
        if aU < 1 and bU < 1 and aL + bL > 1:
            c_min_opp = iv.mpf(aL) + iv.mpf(bL) - iv.mpf(1) + iv_L_r(1 - aU, 1 - bU, r_iv)
            if cU < mp.mpf(c_min_opp.a):
                return True
    return False


def certify_aloha_upper_bound(p_frac, target_C, use_revhc=True, max_nodes=300000):
    r_frac = 1 - 2 * p_frac
    r_iv = iv_frac(r_frac.numerator, r_frac.denominator)
    target = mp.mpf(target_C)
    zero, one = mp.mpf(0), mp.mpf(1)
    stack = [(zero, one, zero, one, zero, one)]
    nodes = 0
    while stack and nodes < max_nodes:
        aL, aU, bL, bU, cL, cU = stack.pop()
        nodes += 1
        if aL > bU:
            continue
        if cU > aU:
            cU = aU
        if cL > cU:
            continue
        if box_is_infeasible(aL, aU, bL, bU, cL, cU, r_iv, use_revhc=use_revhc):
            continue
        mi_iv = iv_aloha_i12_box(iv.mpf([aL, aU]), iv.mpf([bL, bU]), iv.mpf([cL, cU]))
        if mi_iv is None:
            continue
        ub = mp.mpf(mi_iv.b)
        if ub < target:
            continue
        da, db, dc = aU - aL, bU - bL, cU - cL
        if max(da, db, dc) < mp.mpf('1e-9'):
            return False, nodes
        if dc >= da and dc >= db:
            cm = (cL + cU) / 2
            stack.append((aL, aU, bL, bU, cL, cm))
            stack.append((aL, aU, bL, bU, cm, cU))
        elif da >= db:
            am = (aL + aU) / 2
            stack.append((aL, am, bL, bU, cL, cU))
            stack.append((am, aU, bL, bU, cL, cU))
        else:
            bm = (bL + bU) / 2
            stack.append((aL, aU, bL, bm, cL, cU))
            stack.append((aL, aU, bm, bU, cL, cU))
    return (not stack), nodes


def certify_wyner_db_2state_witness(p_frac, p1_frac, q1_frac):
    """Explicit 2-state symmetric-swap Wyner-DB mixture (S ~ Unif{0, 1}, X1 indep X2 | S):
      - S = 0: X1 ~ Bern(p1), X2 ~ Bern(q1) independently
      - S = 1: X1 ~ Bern(q1), X2 ~ Bern(p1) independently
    Checks ALL 6 Wyner-DB inequalities simultaneously (by symmetry, 4 distinct bounds):
      rho * H(U,V)   <= I(X1,X2; Y)
      rho * H(U,V|T) <= I(X1,X2; Y | S)
      rho * H(U|T)   <= I(X1; Y | X2, S)  (= I(X2; Y | X1, S))
      rho * H(U|V)   <= I(X1; Y | X2)     (= I(X2; Y | X1))
    Returns certified lower bound on rho_DB."""
    p_iv = iv_frac(p_frac.numerator, p_frac.denominator)
    one, two, three = iv.mpf(1), iv.mpf(2), iv.mpf(3)
    log2_3 = iv.log(three) / iv.log(two)
    alpha = (one - iv.sqrt(one - two * p_iv)) / two
    h_u_t = iv_h2(alpha)
    h_uv_t = two * h_u_t
    h_u_v = iv_h2(p_iv)
    h_uv = one + h_u_v

    p1 = iv_frac(p1_frac.numerator, p1_frac.denominator)
    q1 = iv_frac(q1_frac.numerator, q1_frac.denominator)

    # Under S=0: (p1, q1)
    c_0 = p1 * q1
    py0_0 = (one - p1) * (one - q1) + c_0 / three
    py1_0 = p1 * (one - q1) + c_0 / three
    py2_0 = (one - p1) * q1 + c_0 / three
    i_cond_uv = iv_entr(py0_0) + iv_entr(py1_0) + iv_entr(py2_0) - c_0 * log2_3

    # Conditional I(X1; Y | X2, S) = (1/2)*I(X1; Y | X2, S=0) + (1/2)*I(X1; Y | X2, S=1)
    def i1_prod(px, py):
        # X1 ~ Bern(px), X2 ~ Bern(py) independent on W_Aloha:
        # X2=0: Y=X1 => h2(px). X2=1: X1=0->2, X1=1->Unif{0,1,2}
        t0 = (one - py) * iv_h2(px)
        t1 = py * (two * iv_entr(px / three) + iv_entr(one - px + px / three) - px * log2_3)
        return t0 + t1

    i_cond_u = (i1_prod(p1, q1) + i1_prod(q1, p1)) / two

    # Marginal joint Q(X1, X2) = (1/2)*P_{p1,q1} + (1/2)*P_{q1,p1}:
    q11 = c_0
    q10 = (p1 * (one - q1) + q1 * (one - p1)) / two
    q01 = q10
    q00 = (one - p1) * (one - q1)
    py0 = q00 + q11 / three
    py1 = q10 + q11 / three
    i_tot = iv_entr(py0) + two * iv_entr(py1) - q11 * log2_3

    # Unconditional I(X1; Y | X2):
    b = q01 + q11
    i1_x2_0 = iv_h2(q10 / (one - b))
    if mp.mpf(b.a) > 0:
        p1_g = q11 / b
        i1_x2_1 = two * iv_entr(p1_g / three) + iv_entr(one - p1_g + p1_g / three) - p1_g * log2_3
    else:
        i1_x2_1 = iv.mpf(0)
    i1_uncond = (one - b) * i1_x2_0 + b * i1_x2_1

    r_tot = i_tot / h_uv
    r_cuv = i_cond_uv / h_uv_t
    r_cu = i_cond_u / h_u_t
    r_u = i1_uncond / h_u_v
    rho_lo = min(mp.mpf(r_tot.a), mp.mpf(r_cuv.a), mp.mpf(r_cu.a), mp.mpf(r_u.a))
    return rho_lo, (r_tot, r_cuv, r_cu, r_u)


def certify_ces_aloha(p_frac, s_frac):
    p = iv_frac(p_frac.numerator, p_frac.denominator)
    s = iv_frac(s_frac.numerator, s_frac.denominator)
    one, two, three = iv.mpf(1), iv.mpf(2), iv.mpf(3)
    log2_3 = iv.log(three) / iv.log(two)
    q11 = (p / two) * s * s
    q10 = s / two - q11
    q00 = one - s + q11
    py0 = q00 + q11 / three
    py1 = q10 + q11 / three
    i12 = iv_entr(py0) + two * iv_entr(py1) - q11 * log2_3
    hy_v0 = (one / two) * iv_h2((one - p) * s)
    ps = p * s
    hy_v1_x2_0 = (one / two) * (one - s) * iv_h2(ps)
    hy_v1_x2_1 = (one / two) * s * (two * iv_entr(ps / three) + iv_entr(one - ps + ps / three))
    i1 = hy_v0 + hy_v1_x2_0 + hy_v1_x2_1 - q11 * log2_3
    h_cond = iv_h2(p)
    h_joint = one + h_cond
    return (i1 - h_cond), (i12 - h_joint)


if __name__ == "__main__":
    print("=== CERTIFIED RESULTS FOR SLOTTED ALOHA GARBLED-COLLISION MAC + DSBS(p) ===\n")

    # 1. CES achievability at rho = 1 for p = 3/25 and p = 123/1000
    for p_f, s_f in [(Fraction(3, 25), Fraction(681, 1000)), (Fraction(123, 1000), Fraction(681, 1000))]:
        m1, m12 = certify_ces_aloha(p_f, s_f)
        print(f"[CES rho=1 at p={p_f}={float(p_f):.4f}, s={s_f}]: "
              f"I1-H(U|V) >= {mp.nstr(mp.mpf(m1.a), 7)}, I12-H(U,V) >= {mp.nstr(mp.mpf(m12.a), 7)}")
        assert mp.mpf(m1.a) > 0 and mp.mpf(m12.a) > 0

    # 2. Global 3D Reverse-HC upper bounds vs KU and 2-state Wyner-DB witnesses
    log2_3 = iv.log(iv.mpf(3)) / iv.log(iv.mpf(2))
    cases = [
        # (p_frac, target_C_revhc, db_p1, db_q1)
        (Fraction(279, 2000), '1.5819', Fraction(2, 3),  Fraction(0, 1)),
        (Fraction(7, 50),     '1.5817', Fraction(2, 3),  Fraction(0, 1)),
        (Fraction(1, 5),      '1.5685', Fraction(16, 25), Fraction(1, 200)),
        (Fraction(1, 4),      '1.5494', Fraction(3, 5),  Fraction(1, 50)),
        (Fraction(3, 10),     '1.5205', Fraction(55, 100), Fraction(5, 100)),
    ]

    for p_frac, targ_C, p1_db, q1_db in cases:
        r_frac = 1 - 2 * p_frac
        p_iv = iv_frac(p_frac.numerator, p_frac.denominator)
        h_joint = iv.mpf(1) + iv_h2(p_iv)
        ok, nodes = certify_aloha_upper_bound(p_frac, targ_C, use_revhc=True)
        assert ok, f"Failed to certify C < {targ_C} at p={p_frac}!"
        rho_revhc_ub = mp.mpf((iv.mpf(targ_C) / h_joint).b)

        # Exact KU witness:
        if r_frac >= Fraction(1, 2):
            c_ku_lo = mp.mpf(log2_3.a)
            rho_ku_lo = mp.mpf((log2_3 / h_joint).a)
        else:
            a_k = iv_frac(31, 100)
            r_iv = iv_frac(r_frac.numerator, r_frac.denominator)
            c_k = a_k * a_k - r_iv * a_k * (iv.mpf(1) - a_k)
            mi_k = iv_aloha_i12_box(a_k, a_k, c_k)
            c_ku_lo = mp.mpf(mi_k.a)
            rho_ku_lo = mp.mpf((mi_k / h_joint).a)

        rho_db_lo, _ = certify_wyner_db_2state_witness(p_frac, p1_db, q1_db)

        print(f"\n[p = {p_frac} = {float(p_frac):.4f}, r = {r_frac} = {float(r_frac):.4f}]")
        print(f"  3D B&B CERTIFIED (nodes={nodes:6d}): I_Aloha < {targ_C}  =>  rho* < {mp.nstr(rho_revhc_ub, 9)}")
        print(f"  KU witness lower bound:            C_KU >= {mp.nstr(c_ku_lo, 8)} =>  rho_KU >= {mp.nstr(rho_ku_lo, 9)}")
        print(f"  2-state Wyner-DB witness ({p1_db},{q1_db}): rho_DB >= {mp.nstr(rho_db_lo, 9)}")
        print(f"  Certified gap (rho_KU - rho_revHC) > {mp.nstr(rho_ku_lo - rho_revhc_ub, 6)}")
        if rho_db_lo > rho_revhc_ub:
            print(f"  Certified gap (rho_DB - rho_revHC) > {mp.nstr(rho_db_lo - rho_revhc_ub, 6)}  [STRICTLY BEATS BOTH KU AND DB!]")
        if p_frac in (Fraction(7, 50), Fraction(279, 2000)):
            assert rho_revhc_ub < 1 and rho_ku_lo > 1 and rho_db_lo > 1
            print(f"  MATCHED-BANDWIDTH IMPOSSIBILITY CERTIFIED: rho* < {mp.nstr(rho_revhc_ub, 8)} < 1 < {mp.nstr(rho_db_lo, 8)} <= rho_DB = rho_KU")
        if p_frac in (Fraction(1, 5), Fraction(1, 4)):
            assert rho_db_lo > rho_revhc_ub and rho_ku_lo > rho_revhc_ub
