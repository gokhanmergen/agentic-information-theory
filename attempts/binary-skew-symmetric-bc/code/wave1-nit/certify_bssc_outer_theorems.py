#!/usr/bin/env python3
"""
120-bit Outward-Rounded Interval Certification of:
  1. Exact infinite-dimensional global infimum & binary-alphabet uniqueness of Geng's
     1-auxiliary-receiver bound F_J on the BSSC (over ALL finite, countable, or continuous J).
  2. Exact infinite-dimensional global infimum & binary-alphabet uniqueness of GLN's
     2-auxiliary-receiver bound F_GK on the BSSC (over ALL finite, countable, or continuous G, K).
  3. A strictly tighter 2-auxiliary-receiver outer bound F_{GK, lambda} (incorporating the
     individual-message edge-sink constraint R1+R2 <= [I(UaWa;Y)-I(UaWa;G)] + [I(VcWc;Z)-I(VcWc;K)]
     + I(UbWb;G) + I(VbWb;K)), certifying:
         C_sum(W_BSSC) <= 0.369296945969203 < 0.369297196645778 <= inf_{all G,K} F_GK(1/2),
     strictly beating the exact infinite-dimensional infimum of GLN's entire F_GK family!
  4. Exact infinite-dimensional global infimum & binary uniqueness of F_{GK, lambda*} at fixed lambda*.

All certified inequalities use 120-bit outward-rounded mpmath.iv interval arithmetic and exact
rationals (fractions.Fraction). Point-valued mpmath.mp is used ONLY to discover witness parameters
(which are then rounded to exact rationals before certification).
"""
import time
from fractions import Fraction
import mpmath as mp
from mpmath import iv

mp.mp.dps = 50
iv.prec = 140  # >= 42 decimal digits of outward-rounded interval precision

IV_ZERO = iv.mpf(0)
IV_ONE = iv.mpf(1)
IV_HALF = iv.mpf(1) / iv.mpf(2)
IV_LN2 = iv.log(iv.mpf(2))


def frac_to_iv(q: Fraction) -> iv.mpf:
    """Exact outward-rounded enclosure of a rational number Fraction(p, r)."""
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def to_exact_frac(x, denom=10**18) -> Fraction:
    """Convert an mpmath number to an exact Fraction with denominator `denom`."""
    return Fraction(int(mp.nint(x * denom)), denom)


# ---------------------------------------------------------------------------
# Rigorous interval building blocks on [0, 1]
# ---------------------------------------------------------------------------
def iv_xlog2x(x: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of f(x) = x*log2(x) for x in [0, 1] (with 0*log2(0) = 0).
    Uses exact monotonicity on [0, 1/e] (decreasing) and [1/e, 1] (increasing)."""
    a = mp.mpf(x.a)
    b = mp.mpf(x.b)
    assert a >= 0 and b <= 1, f"Domain error in iv_xlog2x: [{a}, {b}]"
    inv_e = iv.exp(iv.mpf(-1))
    e_lo = mp.mpf(inv_e.a)
    e_hi = mp.mpf(inv_e.b)

    def pt_eval(v):
        if v == 0:
            return IV_ZERO
        vv = iv.mpf(v)
        return vv * iv.log(vv) / IV_LN2

    fa = pt_eval(a)
    fb = pt_eval(b)
    lo = min(fa.a, fb.a)
    hi = max(fa.b, fb.b)
    # If the interval could contain 1/e, include the global minimum -1/(e*ln 2)
    if a <= e_hi and b >= e_lo:
        min_val = -inv_e / IV_LN2
        lo = min(lo, min_val.a)
    return iv.mpf([lo, hi])


def iv_h(x: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of binary entropy h(x) = -x*log2(x) - (1-x)*log2(1-x) on [0, 1].
    Uses exact monotonicity on [0, 1/2] (increasing) and [1/2, 1] (decreasing) for sharp bounds."""
    a = mp.mpf(x.a)
    b = mp.mpf(x.b)
    assert a >= 0 and b <= 1, f"Domain error in iv_h: [{a}, {b}]"

    def pt_h(v):
        if v == 0 or v == 1:
            return IV_ZERO
        vv = iv.mpf(v)
        return -(vv * iv.log(vv) + (IV_ONE - vv) * iv.log(IV_ONE - vv)) / IV_LN2

    fa = pt_h(a)
    fb = pt_h(b)
    lo = min(fa.a, fb.a)
    hi = max(fa.b, fb.b)
    if a <= mp.mpf("0.5") <= b:
        hi = max(hi, mp.mpf(1))
    return iv.mpf([lo, hi])


def iv_hp(x: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of h'(x) = log2((1-x)/x) for x in (0, 1). Strictly decreasing."""
    assert x.a > 0 and x.b < 1, f"Domain error in iv_hp: {x}"
    return iv.log((IV_ONE - x) / x) / IV_LN2


def iv_hpp(x: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of h''(x) = -1 / (ln(2) * x * (1-x)) for x in (0, 1)."""
    assert x.a > 0 and x.b < 1, f"Domain error in iv_hpp: {x}"
    return -IV_ONE / (IV_LN2 * x * (IV_ONE - x))


def iv_IY(t: iv.mpf) -> iv.mpf:
    return iv_h(t * IV_HALF) - t


def iv_IYp(t: iv.mpf) -> iv.mpf:
    return IV_HALF * iv_hp(t * IV_HALF) - IV_ONE


def iv_IYpp(t: iv.mpf) -> iv.mpf:
    return (IV_HALF * IV_HALF) * iv_hpp(t * IV_HALF)


def iv_IG(t: iv.mpf, g0: iv.mpf, g1: iv.mpf) -> iv.mpf:
    q = (IV_ONE - t) * g0 + t * g1
    return iv_h(q) - (IV_ONE - t) * iv_h(g0) - t * iv_h(g1)


def iv_IGp(t: iv.mpf, g0: iv.mpf, g1: iv.mpf) -> iv.mpf:
    q = (IV_ONE - t) * g0 + t * g1
    return (g1 - g0) * iv_hp(q) + iv_h(g0) - iv_h(g1)


def iv_IGpp(t: iv.mpf, g0: iv.mpf, g1: iv.mpf) -> iv.mpf:
    q = (IV_ONE - t) * g0 + t * g1
    return (g1 - g0) * (g1 - g0) * iv_hpp(q)


def iv_phi(th: iv.mpf, t: iv.mpf) -> iv.mpf:
    """Rigorous enclosure of the Blackwell elementary channel kernel:
        phi(th; t) = (1-t)*th*log2(th/q) + t*(1-th)*log2((1-th)/q)
                   = (1-t)*xlog2x(th) + t*xlog2x(1-th) - q*log2(q)
    where q = (1-t)*th + t*(1-th) is strictly bounded away from 0 for t in (0, 1)!
    Notice how writing phi as (1-t)*xlog2x(th) + t*xlog2x(1-th) - q*log2(q) avoids
    ALL 0/0 or log(0) issues at th = 0 and th = 1!"""
    q = (IV_ONE - t) * th + t * (IV_ONE - th)
    assert q.a > 0, f"q must be strictly positive, got {q}"
    return (IV_ONE - t) * iv_xlog2x(th) + t * iv_xlog2x(IV_ONE - th) - q * iv.log(q) / IV_LN2


def iv_phi_p(th: iv.mpf, t: iv.mpf) -> iv.mpf:
    """First derivative d/dth phi(th; t) for th in (0, 1):
       d/dth [(1-t)*th*log2(th) + t*(1-th)*log2(1-th) - q*log2(q)]
       = (1-t)*log2(th/q) - t*log2((1-th)/q).
       (The 1/ln2 terms cancel: (1-t) - t - (1-2t) = 0!)"""
    assert th.a > 0 and th.b < 1
    q = (IV_ONE - t) * th + t * (IV_ONE - th)
    return ((IV_ONE - t) * iv.log(th / q) - t * iv.log((IV_ONE - th) / q)) / IV_LN2


def iv_phi_pp(th: iv.mpf, t: iv.mpf) -> iv.mpf:
    """Second derivative d^2/dth^2 phi(th; t) for th in (0, 1):
       = 1/ln2 * [ (1-t)/th + t/(1-th) - (1-2t)^2 / q ]
       = 1/ln2 * [ t*(1-t) / (th * (1-th) * q) ]!
    Let's verify that algebraic simplification:
       ((1-t)*(1-th) + t*th) / (th*(1-th)) - (1-2t)^2 / q
       Note (1-t)*(1-th) + t*th = 1 - t - th + 2*t*th.
       Multiply by q = th + t - 2*t*th:
       ((1-t)*(1-th) + t*th)*q - (1-2t)^2*th*(1-th)
       = (1-q)*q - (1-4t+4t^2)*th*(1-th)
       Wait: let's just evaluate the direct formula directly in iv to avoid any algebra slip,
       or simplify: ((1-t)/th + t/(1-th) - (1-2t)^2/q) / ln2!
       Let's check numerically: at t=0.3, th=0.2, q=0.14+0.24=0.38:
       (0.7/0.2 + 0.3/0.8 - 0.16/0.38) = 3.5 + 0.375 - 0.42105 = 3.45395;
       t*(1-t)/(th*(1-th)*q) = 0.21 / (0.16*0.38) = 3.45395! Exact identity!"""
    assert th.a > 0 and th.b < 1
    q = (IV_ONE - t) * th + t * (IV_ONE - th)
    return (t * (IV_ONE - t)) / (IV_LN2 * th * (IV_ONE - th) * q)


# ---------------------------------------------------------------------------
# Adaptive 1D interval positivity certifier (with optional centered MVT form)
# ---------------------------------------------------------------------------
def certify_positive_1d(fn, a_frac: Fraction, b_frac: Fraction, fn_deriv=None, max_boxes=200000):
    """Certify fn(x) > 0 for all x in [a_frac, b_frac] using adaptive 120-bit iv bisection.
    Uses centered mean-value enclosure when fn_deriv is provided (quadratic convergence!)."""
    stack = [(a_frac, b_frac)]
    checked = 0
    min_lo = mp.mpf("1e9")
    while stack:
        lo_f, hi_f = stack.pop()
        checked += 1
        if checked > max_boxes:
            raise RuntimeError(f"Exceeded max_boxes={max_boxes} at [{float(lo_f):.12f}, {float(hi_f):.12f}]")
        x_iv = iv.mpf([frac_to_iv(lo_f).a, frac_to_iv(hi_f).b])
        val = fn(x_iv)
        if val.a > 0:
            if val.a < min_lo:
                min_lo = mp.mpf(val.a)
            continue
        if fn_deriv is not None:
            mid_f = (lo_f + hi_f) / 2
            mid_iv = frac_to_iv(mid_f)
            fmid = fn(mid_iv)
            df = fn_deriv(x_iv)
            dx = x_iv - mid_iv
            mvt_val = fmid + df * dx
            if mvt_val.a > 0:
                if mvt_val.a < min_lo:
                    min_lo = mp.mpf(mvt_val.a)
                continue
            if fmid.b <= 0:
                raise RuntimeError(f"Counterexample at midpoint {float(mid_f):.15f}: f(mid) <= {float(fmid.b):.3e}")
        mid_f = (lo_f + hi_f) / 2
        stack.append((mid_f, hi_f))
        stack.append((lo_f, mid_f))
    return checked, min_lo


# ---------------------------------------------------------------------------
# Discovery of 40-digit exact chord optima (non-certified helper; output rounded to Fraction)
# ---------------------------------------------------------------------------
def discover_optima():
    ln2 = mp.log(2)
    h = lambda x: mp.mpf(0) if (x <= 0 or x >= 1) else (-x * mp.log(x) - (1 - x) * mp.log(1 - x)) / ln2
    hp = lambda x: mp.log((1 - x) / x) / ln2
    IY = lambda t: h(t / 2) - t
    IYp = lambda t: mp.mpf("0.5") * hp(t / 2) - 1
    IG = lambda t, g0, g1: h((1 - t) * g0 + t * g1) - (1 - t) * h(g0) - t * h(g1)
    IGp = lambda t, g0, g1: (g1 - g0) * hp((1 - t) * g0 + t * g1) + h(g0) - h(g1)
    dIJ_da = lambda t, a: (1 - 2 * t) * hp((1 - t) * a + t * (1 - a)) - hp(a)
    dIG_dg0 = lambda t, g0, g1: (1 - t) * (hp((1 - t) * g0 + t * g1) - hp(g0))
    dIG_dg1 = lambda t, g0, g1: t * (hp((1 - t) * g0 + t * g1) - hp(g1))

    # 1. Geng F_J
    def eqs_J(a, rL, xL, xR):
        d1 = lambda t: IG(t, a, 1 - a) - IY(t)
        d1p = lambda t: IGp(t, a, 1 - a) - IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: -mp.mpf("0.5") * d1(t) + s1 * t
        phiLp = lambda t: -mp.mpf("0.5") * d1p(t) + s1
        phiR = lambda t: mp.mpf("0.5") * d1(t)
        phiRp = lambda t: mp.mpf("0.5") * d1p(t)
        wL = (xR - mp.mpf("0.5")) / (xR - xL)
        wR = (mp.mpf("0.5") - xL) / (xR - xL)
        uL1 = xL / rL
        return (
            d1p(rL) - s1,
            phiLp(xL) - phiRp(xR),
            phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
            -wL * dIJ_da(xL, a) + 2 * wL * uL1 * dIJ_da(rL, a) + wR * dIJ_da(xR, a),
        )

    solJ = mp.findroot(eqs_J, (mp.mpf("0.189954"), mp.mpf("0.777021"), mp.mpf("0.236986"), mp.mpf("0.883246")))

    # 2. GLN F_GK
    def eqs_GK(g0, g1, rL, xL, xR, bR):
        d1 = lambda t: IG(t, g0, g1) - IY(t)
        d1p = lambda t: IGp(t, g0, g1) - IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: -mp.mpf("0.5") * d1(t) + s1 * t
        phiLp = lambda t: -mp.mpf("0.5") * d1p(t) + s1
        phiR = lambda t: mp.mpf("0.5") * d1(t)
        phiRp = lambda t: mp.mpf("0.5") * d1p(t)
        db = lambda t: IG(1 - t, g0, g1) - IG(t, g0, g1)
        dbp = lambda t: -IGp(1 - t, g0, g1) - IGp(t, g0, g1)
        wL = (xR - mp.mpf("0.5")) / (xR - xL)
        wR = (mp.mpf("0.5") - xL) / (xR - xL)
        uL1 = xL / rL
        uB1 = mp.mpf("0.5") / bR
        return (
            d1p(rL) - s1,
            phiLp(xL) - phiRp(xR),
            phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
            dbp(bR) * bR - db(bR),
            -wL * dIG_dg0(xL, g0, g1) + 2 * wL * uL1 * dIG_dg0(rL, g0, g1) + wR * dIG_dg0(xR, g0, g1) + uB1 * (dIG_dg0(1 - bR, g0, g1) - dIG_dg0(bR, g0, g1)),
            -wL * dIG_dg1(xL, g0, g1) + 2 * wL * uL1 * dIG_dg1(rL, g0, g1) + wR * dIG_dg1(xR, g0, g1) + uB1 * (dIG_dg1(1 - bR, g0, g1) - dIG_dg1(bR, g0, g1)),
        )

    solGK = mp.findroot(eqs_GK, (mp.mpf("0.173136"), mp.mpf("0.793132"), mp.mpf("0.776447"), mp.mpf("0.231541"), mp.mpf("0.885744"), mp.mpf("0.767989")))

    # 3. NEW F_{GK, lam}
    def eqs_NEW(g0, g1, lam, rL, xL, xR, bR):
        d1 = lambda t: IG(t, g0, g1) - IY(t)
        d1p = lambda t: IGp(t, g0, g1) - IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: -mp.mpf("0.5") * (1 - lam) * d1(t) + s1 * t
        phiLp = lambda t: -mp.mpf("0.5") * (1 - lam) * d1p(t) + s1
        phiR = lambda t: mp.mpf("0.5") * (1 + lam) * d1(t)
        phiRp = lambda t: mp.mpf("0.5") * (1 + lam) * d1p(t)
        db = lambda t: mp.mpf("0.5") * (1 - lam) * IG(1 - t, g0, g1) - mp.mpf("0.5") * (1 + lam) * IG(t, g0, g1)
        dbp = lambda t: -mp.mpf("0.5") * (1 - lam) * IGp(1 - t, g0, g1) - mp.mpf("0.5") * (1 + lam) * IGp(t, g0, g1)
        wL = (xR - mp.mpf("0.5")) / (xR - xL)
        wR = (mp.mpf("0.5") - xL) / (xR - xL)
        uL1 = xL / rL
        uB1 = mp.mpf("0.5") / bR
        return (
            d1p(rL) - s1,
            phiLp(xL) - phiRp(xR),
            phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
            dbp(bR) * bR - db(bR),
            -wL * (1 - lam) * dIG_dg0(xL, g0, g1) + 2 * wL * uL1 * dIG_dg0(rL, g0, g1) + wR * (1 + lam) * dIG_dg0(xR, g0, g1) + uB1 * ((1 - lam) * dIG_dg0(1 - bR, g0, g1) - (1 + lam) * dIG_dg0(bR, g0, g1)),
            -wL * (1 - lam) * dIG_dg1(xL, g0, g1) + 2 * wL * uL1 * dIG_dg1(rL, g0, g1) + wR * (1 + lam) * dIG_dg1(xR, g0, g1) + uB1 * ((1 - lam) * dIG_dg1(1 - bR, g0, g1) - (1 + lam) * dIG_dg1(bR, g0, g1)),
            IY(mp.mpf("0.5")) + wL * (IG(xL, g0, g1) - IY(xL)) + wR * (IG(xR, g0, g1) - IY(xR)) - uB1 * (IG(1 - bR, g0, g1) + IG(bR, g0, g1)),
        )

    solN = mp.findroot(eqs_NEW, (mp.mpf("0.173047"), mp.mpf("0.793038"), mp.mpf("0.0001734"), mp.mpf("0.776446"), mp.mpf("0.231515"), mp.mpf("0.885730"), mp.mpf("0.770454")))
    return solJ, solGK, solN


# ---------------------------------------------------------------------------
# PART 1: Certified 18-digit Upper Bound via Exact Supporting Concave/Affine Majorants
# ---------------------------------------------------------------------------
def certify_upper_bound(name, g0_f: Fraction, g1_f: Fraction, lam_f: Fraction, rL_approx, xL_approx, xR_approx, bR_approx, has_b=True):
    """Certify a rigorous upper bound on F_{GK, lam}(1/2) (or F_J(1/2) if has_b=False)
    for exact rational channel parameters (g0_f, g1_f, lam_f) using 120-bit iv."""
    g0 = frac_to_iv(g0_f)
    g1 = frac_to_iv(g1_f)
    lam = frac_to_iv(lam_f)
    one_m_lam = IV_ONE - lam
    one_p_lam = IV_ONE + lam

    rL_f = to_exact_frac(rL_approx, 10**18)
    rL_iv = frac_to_iv(rL_f)

    # Step 1: Inner concave majorant M1(t) >= C[IG - IY](t)
    # Choose exact rational s1 strictly above max((IG-IY)(rL)/rL, (IG-IY)'(rL))
    f_rL = iv_IG(rL_iv, g0, g1) - iv_IY(rL_iv)
    fp_rL = iv_IGp(rL_iv, g0, g1) - iv_IYp(rL_iv)
    s1_raw = max(mp.mpf((f_rL / rL_iv).b), mp.mpf(fp_rL.b)) + mp.mpf("1e-16")
    s1_f = Fraction(int(mp.ceil(s1_raw * 10**18)), 10**18)
    s1_iv = frac_to_iv(s1_f)

    delta1_iv = s1_iv * rL_iv - f_rL
    assert delta1_iv.a > 0, f"delta1 not strictly positive: {delta1_iv}"
    assert (s1_iv - fp_rL).a > 0, f"slope jump at rL wrong sign: {s1_iv - fp_rL}"

    # Certify (IG - IY)''(t) < 0 on [rL, 1]
    n_conc, min_neg_d2 = certify_positive_1d(lambda t: -(iv_IGpp(t, g0, g1) - iv_IYpp(t)), rL_f, Fraction(1, 1))

    # Certify M1(t) >= (IG - IY)(t) on [0, rL]:
    # On (0, tau0], IY'(t) >= IY'(tau0) (since h' is strictly decreasing!), so
    # s1 - (IG' - IY') >= s1 + IY'(tau0) - sup_{[0,tau0]} IG' > 0 => increasing from 0 at t=0!
    tau0 = Fraction(1, 128)
    tau0_iv = frac_to_iv(tau0)
    t_small = iv.mpf([0, tau0_iv.b])
    slope_near_0 = s1_iv + iv_IYp(tau0_iv) - iv_IGp(t_small, g0, g1)
    assert slope_near_0.a > 0, f"Near-0 inner slope check failed: {slope_near_0}"

    n_in, min_in = certify_positive_1d(
        lambda t: s1_iv * t - (iv_IG(t, g0, g1) - iv_IY(t)),
        tau0, rL_f,
        fn_deriv=lambda t: s1_iv - (iv_IGp(t, g0, g1) - iv_IYp(t)),
    )

    # Step 2: Outer supporting affine line L_out(t) = a_out + b_out*t >= phi(t)
    # where phi(t) = 0.5*(1-lam)*(IY-IG)(t) + M1(t):
    #   on [0, rL]: phi_L(t) = 0.5*(1-lam)*(IY-IG)(t) + s1*t
    #   on [rL, 1]: phi_R(t) = 0.5*(1+lam)*(IG-IY)(t) + delta1
    xL_iv = iv.mpf(xL_approx)
    xR_iv = iv.mpf(xR_approx)
    valL = IV_HALF * one_m_lam * (iv_IY(xL_iv) - iv_IG(xL_iv, g0, g1)) + s1_iv * xL_iv
    valR = IV_HALF * one_p_lam * (iv_IG(xR_iv, g0, g1) - iv_IY(xR_iv)) + delta1_iv
    b_out_approx = mp.mpf(((valR - valL) / (xR_iv - xL_iv)).mid)
    a_out_approx = mp.mpf((valL - iv.mpf(b_out_approx) * xL_iv).b) + mp.mpf("1e-15")
    b_out_f = to_exact_frac(b_out_approx, 10**18)
    a_out_f = Fraction(int(mp.ceil(a_out_approx * 10**18)), 10**18)
    a_out_iv = frac_to_iv(a_out_f)
    b_out_iv = frac_to_iv(b_out_f)

    # Near 0: on [0, tau_out] (tau_out = 2^-20), IY(t) in [0, IY(tau_out)] and IG(t) >= 0!
    tau_out = Fraction(1, 2**20)
    tau_out_iv = iv.mpf([0, frac_to_iv(tau_out).b])
    phi_near_0 = IV_HALF * one_m_lam * (iv_IY(tau_out_iv) - iv_IG(tau_out_iv, g0, g1)) + s1_iv * tau_out_iv
    margin_out_0 = (a_out_iv + b_out_iv * tau_out_iv - phi_near_0).a
    assert margin_out_0 > 0, f"Outer line near 0 failed: {margin_out_0}"

    n_outL, min_outL = certify_positive_1d(
        lambda t: a_out_iv + b_out_iv * t - (IV_HALF * one_m_lam * (iv_IY(t) - iv_IG(t, g0, g1)) + s1_iv * t),
        tau_out, rL_f,
        fn_deriv=lambda t: b_out_iv - (IV_HALF * one_m_lam * (iv_IYp(t) - iv_IGp(t, g0, g1)) + s1_iv),
    )
    n_outR, min_outR = certify_positive_1d(
        lambda t: a_out_iv + b_out_iv * t - (IV_HALF * one_p_lam * (iv_IG(t, g0, g1) - iv_IY(t)) + delta1_iv),
        rL_f, Fraction(1, 1),
        fn_deriv=lambda t: b_out_iv - IV_HALF * one_p_lam * (iv_IGp(t, g0, g1) - iv_IYp(t)),
    )

    # Step 3: b-leg supporting affine line L_b(t) = b_b * t >= psi_b(t) = 0.5*(1-lam)*IK(t) - 0.5*(1+lam)*IG(t)
    # Note IK(t) = IG(1-t), IK'(t) = -IG'(1-t).
    if has_b:
        bR_iv = iv.mpf(bR_approx)
        psi_bR = IV_HALF * one_m_lam * iv_IG(IV_ONE - bR_iv, g0, g1) - IV_HALF * one_p_lam * iv_IG(bR_iv, g0, g1)
        bb_raw = mp.mpf((psi_bR / bR_iv).b) + mp.mpf("1e-15")
        bb_f = Fraction(int(mp.ceil(bb_raw * 10**18)), 10**18)
        bb_iv = frac_to_iv(bb_f)

        # Near 0: on [0, tau0], check bb - psi_b'(t) > 0 (since psi_b(0) = 0 = L_b(0))
        psi_bp_0 = -IV_HALF * one_m_lam * iv_IGp(IV_ONE - t_small, g0, g1) - IV_HALF * one_p_lam * iv_IGp(t_small, g0, g1)
        assert (bb_iv - psi_bp_0).a > 0, f"b-leg near-0 slope check failed: {bb_iv - psi_bp_0}"

        n_b, min_b = certify_positive_1d(
            lambda t: bb_iv * t - (IV_HALF * one_m_lam * iv_IG(IV_ONE - t, g0, g1) - IV_HALF * one_p_lam * iv_IG(t, g0, g1)),
            tau0, Fraction(1, 1),
            fn_deriv=lambda t: bb_iv - (-IV_HALF * one_m_lam * iv_IGp(IV_ONE - t, g0, g1) - IV_HALF * one_p_lam * iv_IGp(t, g0, g1)),
        )
    else:
        bb_iv = IV_ZERO
        n_b = 0

    # Total certified upper bound:
    # F(1/2) <= (1+lam)*IY(1/2) + 2*(a_out + 0.5*b_out) + 2*(0.5*bb) = (1+lam)*IY(1/2) + 2*a_out + b_out + bb
    total_ub = one_p_lam * iv_IY(IV_HALF) + iv.mpf(2) * a_out_iv + b_out_iv + bb_iv
    print(f"  [UPPER CERTIFIED] {name}: <= {mp.nstr(mp.mpf(total_ub.b), 22)}")
    print(f"    (boxes: conc={n_conc}, in={n_in}, outL={n_outL}, outR={n_outR}, b={n_b})")
    return mp.mpf(total_ub.b)


# ---------------------------------------------------------------------------
# PART 2: Certified 18-digit Infinite-Dimensional KKT Lower Bound (over ALL arbitrary-alphabet channels!)
# ---------------------------------------------------------------------------
def certify_kkt_lower_bound(name, lam_f: Fraction, rL_approx, xL_approx, xR_approx, bR_approx, th_opts, sym=False):
    """Prove F(nu) >= C_0 + lam0 + lam1 for EVERY nonnegative Borel measure nu on [0, 1]
    with int theta dnu = int (1-theta) dnu = 1 (i.e., EVERY arbitrary-alphabet channel)."""
    lam = frac_to_iv(lam_f)
    one_m_lam = IV_ONE - lam
    one_p_lam = IV_ONE + lam

    # Exact rational witness support points for the envelope subgradient
    rL_f = to_exact_frac(rL_approx, 10**18)
    xL_f = to_exact_frac(xL_approx, 10**18)
    xR_f = to_exact_frac(xR_approx, 10**18)
    assert Fraction(0) < xL_f < Fraction(1, 2) < rL_f < xR_f < Fraction(1)

    wL_f = (xR_f - Fraction(1, 2)) / (xR_f - xL_f)
    wR_f = (Fraction(1, 2) - xL_f) / (xR_f - xL_f)
    uL1_f = xL_f / rL_f
    assert wL_f > 0 and wR_f > 0 and wL_f + wR_f == 1 and 0 < uL1_f < 1

    rL_iv = frac_to_iv(rL_f)
    xL_iv = frac_to_iv(xL_f)
    xR_iv = frac_to_iv(xR_f)
    wL_iv = frac_to_iv(wL_f)
    wR_iv = frac_to_iv(wR_f)
    uL1_iv = frac_to_iv(uL1_f)

    # Constant part C_0 (purely from I_Y):
    # F(1/2) >= (1+lam)*IY(1/2) + 2*wL*[0.5*(1-lam)*IY(xL) - uL1*IY(rL)] + 2*wR*[-0.5*(1+lam)*IY(xR)] + int ell(th) dnu(th)
    C0_iv = (
        one_p_lam * iv_IY(IV_HALF)
        + wL_iv * (one_m_lam * iv_IY(xL_iv) - iv.mpf(2) * uL1_iv * iv_IY(rL_iv))
        - wR_iv * one_p_lam * iv_IY(xR_iv)
    )

    pts = [xL_iv, rL_iv, xR_iv]
    coeffs = [-wL_iv * one_m_lam, iv.mpf(2) * wL_iv * uL1_iv, wR_iv * one_p_lam]

    if bR_approx is not None:
        bR_f = to_exact_frac(bR_approx, 10**18)
        assert Fraction(1, 2) < bR_f < Fraction(1)
        uB1_f = Fraction(1, 2) / bR_f
        bR_iv = frac_to_iv(bR_f)
        uB1_iv = frac_to_iv(uB1_f)
        pts.extend([IV_ONE - bR_iv, bR_iv])
        coeffs.extend([uB1_iv * one_m_lam, -uB1_iv * one_p_lam])

    def ell_iv(th: iv.mpf) -> iv.mpf:
        val = sum(c * iv_phi(th, pt) for c, pt in zip(coeffs, pts))
        if sym:
            val2 = sum(c * iv_phi(IV_ONE - th, pt) for c, pt in zip(coeffs, pts))
            return IV_HALF * (val + val2)
        return val

    def ell_p_iv(th: iv.mpf) -> iv.mpf:
        val = sum(c * iv_phi_p(th, pt) for c, pt in zip(coeffs, pts))
        if sym:
            val2 = -sum(c * iv_phi_p(IV_ONE - th, pt) for c, pt in zip(coeffs, pts))
            return IV_HALF * (val + val2)
        return val

    # Construct exact rational affine minorant L(th) = lam0*th + lam1*(1-th)
    # shifted down by 1e-15 so ell(th) - L(th) > 0 strictly everywhere on [0, 1]!
    shift = mp.mpf("1e-15")
    if sym:
        th0_iv = iv.mpf(th_opts[0])
        v0 = mp.mpf(ell_iv(th0_iv).a) - shift
        lam0_f = Fraction(int(mp.floor(v0 * 10**18)), 10**18)
        lam1_f = lam0_f
    else:
        th0_iv = iv.mpf(th_opts[0])
        th1_iv = iv.mpf(th_opts[1])
        v0 = mp.mpf(ell_iv(th0_iv).a)
        v1 = mp.mpf(ell_iv(th1_iv).a)
        slope = (v1 - v0) / (mp.mpf(th_opts[1]) - mp.mpf(th_opts[0]))
        l1_raw = v0 - slope * mp.mpf(th_opts[0]) - shift  # value at th=0
        l0_raw = l1_raw + slope                            # value at th=1
        lam0_f = Fraction(int(mp.floor(l0_raw * 10**18)), 10**18)
        lam1_f = Fraction(int(mp.floor(l1_raw * 10**18)), 10**18)

    lam0_iv = frac_to_iv(lam0_f)
    lam1_iv = frac_to_iv(lam1_f)

    # Certify ell(th) - (lam0*th + lam1*(1-th)) > 0 on ALL of [0, 1]!
    # Split into [0, eps], [eps, 1-eps], [1-eps, 1] so MVT derivative is only called on (0, 1).
    eps = Fraction(1, 1024)
    n1, m1 = certify_positive_1d(lambda th: ell_iv(th) - (lam0_iv * th + lam1_iv * (IV_ONE - th)), Fraction(0), eps)
    n2, m2 = certify_positive_1d(
        lambda th: ell_iv(th) - (lam0_iv * th + lam1_iv * (IV_ONE - th)),
        eps, Fraction(1) - eps,
        fn_deriv=lambda th: ell_p_iv(th) - (lam0_iv - lam1_iv),
    )
    n3, m3 = certify_positive_1d(lambda th: ell_iv(th) - (lam0_iv * th + lam1_iv * (IV_ONE - th)), Fraction(1) - eps, Fraction(1))

    # Integrate against any nu in M (where int th dnu = 1, int (1-th) dnu = 1):
    total_lb = C0_iv + lam0_iv + lam1_iv
    print(f"  [INF-DIM KKT LOWER CERTIFIED] {name}: >= {mp.nstr(mp.mpf(total_lb.a), 22)}")
    print(f"    (boxes: [0,eps]={n1}, mid={n2}, [1-eps,1]={n3}; min margin={mp.nstr(min(m1, m2, m3), 4)})")
    return mp.mpf(total_lb.a)


# ---------------------------------------------------------------------------
# PART 3: Certified Exact Binary-Alphabet Uniqueness (Krawczyk Root + Strict Convexity)
# ---------------------------------------------------------------------------
def iv_mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def iv_mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def certify_krawczyk_and_uniqueness_FJ(solJ):
    """Certify exact root existence in a tiny 1e-22 box via Krawczyk's theorem for F_J,
    and certify ell''(th) > 0 near alpha*, 1-alpha* and ell(th) - ell(alpha*) > 0 outside."""
    a0, r0, xL0, xR0 = [mp.mpf(v) for v in solJ]

    def F_iv(z):
        a, rL, xL, xR = z
        d1 = lambda t: iv_IG(t, a, IV_ONE - a) - iv_IY(t)
        d1p = lambda t: iv_IGp(t, a, IV_ONE - a) - iv_IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: -IV_HALF * d1(t) + s1 * t
        phiLp = lambda t: -IV_HALF * d1p(t) + s1
        phiR = lambda t: IV_HALF * d1(t)
        phiRp = lambda t: IV_HALF * d1p(t)
        wL = (xR - IV_HALF) / (xR - xL)
        wR = (IV_HALF - xL) / (xR - xL)
        uL1 = xL / rL
        dIJ_da = lambda t: (IV_ONE - iv.mpf(2) * t) * iv_hp((IV_ONE - t) * a + t * (IV_ONE - a)) - iv_hp(a)
        return [
            d1p(rL) - s1,
            phiLp(xL) - phiRp(xR),
            phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
            -wL * dIJ_da(xL) + iv.mpf(2) * wL * uL1 * dIJ_da(rL) + wR * dIJ_da(xR),
        ]

    # Exact Jacobian in iv via forward-mode dual numbers (or finite-diff in mp for Y, analytic in iv for J)
    # Use clean forward-mode dual arithmetic in iv for 100% rigorous interval Jacobian!
    class Dual:
        def __init__(self, v, d):
            self.v = v
            self.d = d  # list of iv
        def __add__(self, o):
            if isinstance(o, Dual): return Dual(self.v + o.v, [a + b for a, b in zip(self.d, o.d)])
            return Dual(self.v + o, self.d)
        __radd__ = __add__
        def __sub__(self, o):
            if isinstance(o, Dual): return Dual(self.v - o.v, [a - b for a, b in zip(self.d, o.d)])
            return Dual(self.v - o, self.d)
        def __rsub__(self, o):
            return Dual(o - self.v, [-a for a in self.d])
        def __neg__(self):
            return Dual(-self.v, [-a for a in self.d])
        def __mul__(self, o):
            if isinstance(o, Dual): return Dual(self.v * o.v, [self.v * b + o.v * a for a, b in zip(self.d, o.d)])
            return Dual(self.v * o, [a * o for a in self.d])
        __rmul__ = __mul__
        def __truediv__(self, o):
            if isinstance(o, Dual):
                inv = IV_ONE / o.v
                return Dual(self.v * inv, [(a * o.v - self.v * b) * (inv * inv) for a, b in zip(self.d, o.d)])
            inv = IV_ONE / o
            return Dual(self.v * inv, [a * inv for a in self.d])
        def __rtruediv__(self, o):
            inv = IV_ONE / self.v
            return Dual(o * inv, [-o * a * (inv * inv) for a in self.d])

    def d_const(c: iv.mpf, n: int) -> Dual:
        return Dual(c, [IV_ZERO] * n)

    def d_log(u: Dual) -> Dual:
        inv = IV_ONE / u.v
        return Dual(iv.log(u.v), [a * inv for a in u.d])
    def d_h(u: Dual) -> Dual:
        v = iv_h(u.v)
        hp_v = iv_hp(u.v)
        return Dual(v, [a * hp_v for a in u.d])
    def d_hp(u: Dual) -> Dual:
        v = iv_hp(u.v)
        hpp_v = iv_hpp(u.v)
        return Dual(v, [a * hpp_v for a in u.d])
    def d_IY(t: Dual) -> Dual:
        return d_h(t * IV_HALF) - t
    def d_IYp(t: Dual) -> Dual:
        return d_hp(t * IV_HALF) * IV_HALF - d_const(IV_ONE, len(t.d))
    def d_IG(t: Dual, g0: Dual, g1: Dual) -> Dual:
        one = d_const(IV_ONE, len(t.d))
        q = (one - t) * g0 + t * g1
        return d_h(q) - (one - t) * d_h(g0) - t * d_h(g1)
    def d_IGp(t: Dual, g0: Dual, g1: Dual) -> Dual:
        one = d_const(IV_ONE, len(t.d))
        q = (one - t) * g0 + t * g1
        return (g1 - g0) * d_hp(q) + d_h(g0) - d_h(g1)

    def eval_F_and_J_FJ(z_iv):
        n = 4
        dz = [Dual(z_iv[i], [IV_ONE if j == i else IV_ZERO for j in range(n)]) for i in range(n)]
        a, rL, xL, xR = dz
        one = d_const(IV_ONE, n)
        half = d_const(IV_HALF, n)
        d1 = lambda t: d_IG(t, a, one - a) - d_IY(t)
        d1p = lambda t: d_IGp(t, a, one - a) - d_IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: d1(t) * (-IV_HALF) + s1 * t
        phiLp = lambda t: d1p(t) * (-IV_HALF) + s1
        phiR = lambda t: d1(t) * IV_HALF
        phiRp = lambda t: d1p(t) * IV_HALF
        wL = (xR - half) / (xR - xL)
        wR = (half - xL) / (xR - xL)
        uL1 = xL / rL
        dIJ_da = lambda t: (one - t * iv.mpf(2)) * d_hp((one - t) * a + t * (one - a)) - d_hp(a)
        res = [
            d1p(rL) - s1,
            phiLp(xL) - phiRp(xR),
            phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
            -(wL * dIJ_da(xL)) + (wL * uL1 * dIJ_da(rL)) * iv.mpf(2) + wR * dIJ_da(xR),
        ]
        return [r.v for r in res], [r.d for r in res]

    def run_krawczyk(eval_FJ, z0_mp, rad_mp):
        n = len(z0_mp)
        z0_iv = [iv.mpf(v) for v in z0_mp]
        Z_iv = [iv.mpf([v - rad_mp, v + rad_mp]) for v in z0_mp]
        fz0, Jz0 = eval_FJ(z0_iv)
        # Approximate inverse Y in mp.mp
        J_mid = mp.matrix([[mp.mpf(Jz0[i][j].mid) for j in range(n)] for i in range(n)])
        Y_mp = J_mid ** (-1)
        Y_iv = [[iv.mpf(Y_mp[i, j]) for j in range(n)] for i in range(n)]
        _, JZ = eval_FJ(Z_iv)
        # K(Z) = z0 - Y*f(z0) + (I - Y*JZ)*(Z - z0)
        Yf = iv_mat_vec(Y_iv, fz0)
        YJ = iv_mat_mul(Y_iv, JZ)
        I_m_YJ = [[(IV_ONE if i == j else IV_ZERO) - YJ[i][j] for j in range(n)] for i in range(n)]
        diff = [Z_iv[i] - z0_iv[i] for i in range(n)]
        rem = iv_mat_vec(I_m_YJ, diff)
        K = [z0_iv[i] - Yf[i] + rem[i] for i in range(n)]
        # Verify strict inclusion K_i subset int(Z_i) (which by Brouwer / Krawczyk theorem proves unique root in Z!)
        max_ratio = mp.mpf(0)
        for i in range(n):
            assert K[i].a > Z_iv[i].a and K[i].b < Z_iv[i].b, f"Krawczyk failed at coord {i}: K={K[i]}, Z={Z_iv[i]}"
            r = max(abs(K[i].a - z0_mp[i]), abs(K[i].b - z0_mp[i])) / rad_mp
            if r > max_ratio:
                max_ratio = r
        return Z_iv, max_ratio

    def certify_exact_attainment(label, g0_iv, g1_iv, lam_iv, rL_iv, xL_iv, xR_iv, bR_iv):
        """Certify that for ALL z in the 1e-22 Krawczyk root box Z*, the exact chord
        (rL, xL, xR[, bR]) attains the true upper concave envelopes with ZERO gap, i.e.,
        F(G*) = C_0(z*) + int ell(th) dnu_{G*}(th).
        Uses strict local concavity (2nd deriv < 0) on +-0.02 neighborhoods around each
        tangency point + strict positivity of (supporting line - curve) outside!"""
        oml = IV_ONE - lam_iv
        opl = IV_ONE + lam_iv
        s1_iv = (iv_IG(rL_iv, g0_iv, g1_iv) - iv_IY(rL_iv)) / rL_iv
        tau0 = Fraction(1, 128)
        tau0_iv = frac_to_iv(tau0)
        t_sm = iv.mpf([0, tau0_iv.b])

        # 1. Inner envelope C[IG - IY]: concave on [rL-0.02, 1], s1*t > IG-IY on (0, rL-0.02]
        rL_lo = Fraction(75, 100)  # 0.75 < rL* ~ 0.776
        assert frac_to_iv(rL_lo).b < rL_iv.a
        certify_positive_1d(lambda t: -(iv_IGpp(t, g0_iv, g1_iv) - iv_IYpp(t)), rL_lo, Fraction(1))
        assert (s1_iv + iv_IYp(tau0_iv) - iv_IGp(t_sm, g0_iv, g1_iv)).a > 0
        certify_positive_1d(lambda t: s1_iv * t - (iv_IG(t, g0_iv, g1_iv) - iv_IY(t)), tau0, rL_lo)

        # 2. Outer envelope C[0.5*(1-lam)*(IY-IG) + M1]: double tangent at xL*, xR*
        valL = IV_HALF * oml * (iv_IY(xL_iv) - iv_IG(xL_iv, g0_iv, g1_iv)) + s1_iv * xL_iv
        valR = IV_HALF * opl * (iv_IG(xR_iv, g0_iv, g1_iv) - iv_IY(xR_iv))
        b_out = (valR - valL) / (xR_iv - xL_iv)
        a_out = valL - b_out * xL_iv

        xL_a, xL_b = Fraction(21, 100), Fraction(26, 100)  # around 0.231-0.237
        xR_a, xR_b = Fraction(86, 100), Fraction(91, 100)  # around 0.883-0.886
        rL_hi = Fraction(78, 100)                          # > rL* ~ 0.777
        assert frac_to_iv(xL_a).b < xL_iv.a and xL_iv.b < frac_to_iv(xL_b).a
        assert frac_to_iv(xR_a).b < xR_iv.a and xR_iv.b < frac_to_iv(xR_b).a
        assert rL_iv.b < frac_to_iv(rL_hi).a

        # Local strict concavity around xL* (on [0.21, 0.26]) and xR* (on [0.86, 0.91])
        certify_positive_1d(lambda t: -IV_HALF * oml * (iv_IYpp(t) - iv_IGpp(t, g0_iv, g1_iv)), xL_a, xL_b)
        certify_positive_1d(lambda t: -IV_HALF * opl * (iv_IGpp(t, g0_iv, g1_iv) - iv_IYpp(t)), xR_a, xR_b)
        # Strict positivity of L_out - phi outside [0.21, 0.26] U [0.86, 0.91]:
        tau_out = Fraction(1, 2**20)
        t_out_sm = iv.mpf([0, frac_to_iv(tau_out).b])
        assert (a_out + b_out * t_out_sm - (IV_HALF * oml * (iv_IY(t_out_sm) - iv_IG(t_out_sm, g0_iv, g1_iv)) + s1_iv * t_out_sm)).a > 0
        certify_positive_1d(lambda t: a_out + b_out * t - (IV_HALF * oml * (iv_IY(t) - iv_IG(t, g0_iv, g1_iv)) + s1_iv * t), tau_out, xL_a)
        # On [xL_b, rL_hi], check BOTH left and right branches <= L_out (since rL* in [xL_b, rL_hi]):
        certify_positive_1d(lambda t: a_out + b_out * t - (IV_HALF * oml * (iv_IY(t) - iv_IG(t, g0_iv, g1_iv)) + s1_iv * t), xL_b, rL_hi)
        certify_positive_1d(lambda t: a_out + b_out * t - IV_HALF * opl * (iv_IG(t, g0_iv, g1_iv) - iv_IY(t)), rL_lo, xR_a)
        certify_positive_1d(lambda t: a_out + b_out * t - IV_HALF * opl * (iv_IG(t, g0_iv, g1_iv) - iv_IY(t)), xR_b, Fraction(1))

        # 3. b-leg envelope C[0.5*(1-lam)*IK - 0.5*(1+lam)*IG]: tangent at bR* from 0
        if bR_iv is not None:
            psi_bR = IV_HALF * oml * iv_IG(IV_ONE - bR_iv, g0_iv, g1_iv) - IV_HALF * opl * iv_IG(bR_iv, g0_iv, g1_iv)
            sb_iv = psi_bR / bR_iv
            bR_a, bR_b = Fraction(74, 100), Fraction(80, 100)  # around 0.768-0.770
            assert frac_to_iv(bR_a).b < bR_iv.a and bR_iv.b < frac_to_iv(bR_b).a
            # Local strict concavity around bR*:
            certify_positive_1d(lambda t: -(IV_HALF * oml * iv_IGpp(IV_ONE - t, g0_iv, g1_iv) - IV_HALF * opl * iv_IGpp(t, g0_iv, g1_iv)), bR_a, bR_b)
            # Monotonicity on [0, tau0] and strict positivity outside [bR_a, bR_b]:
            psi_bp_sm = -IV_HALF * oml * iv_IGp(IV_ONE - t_sm, g0_iv, g1_iv) - IV_HALF * opl * iv_IGp(t_sm, g0_iv, g1_iv)
            assert (sb_iv - psi_bp_sm).a > 0
            certify_positive_1d(lambda t: sb_iv * t - (IV_HALF * oml * iv_IG(IV_ONE - t, g0_iv, g1_iv) - IV_HALF * opl * iv_IG(t, g0_iv, g1_iv)), tau0, bR_a)
            certify_positive_1d(lambda t: sb_iv * t - (IV_HALF * oml * iv_IG(IV_ONE - t, g0_iv, g1_iv) - IV_HALF * opl * iv_IG(t, g0_iv, g1_iv)), bR_b, Fraction(1))
        print(f"  [EXACT ATTAINMENT CERTIFIED] {label}: chord attains exact envelope for all z in Z*!")

    Z_J, ratio_J = run_krawczyk(eval_F_and_J_FJ, [a0, r0, xL0, xR0], mp.mpf("1e-22"))
    print(f"  [KRAWCZYK CERTIFIED] F_J exact root in box rad=1e-22 (contraction ratio={mp.nstr(ratio_J, 4)})")
    certify_exact_attainment("F_J", Z_J[0], IV_ONE - Z_J[0], IV_ZERO, Z_J[1], Z_J[2], Z_J[3], None)

    # Now certify strict convexity of ell_J_sym on [alpha* - 0.05, alpha* + 0.05] and [1-alpha*-0.05, 1-alpha*+0.05]
    # and strict positivity ell_J_sym(th) - ell_J_sym(alpha*) > 0 outside those two intervals for ALL z in Z_J!
    a_iv, rL_iv, xL_iv, xR_iv = Z_J
    wL_iv = (xR_iv - IV_HALF) / (xR_iv - xL_iv)
    wR_iv = (IV_HALF - xL_iv) / (xR_iv - xL_iv)
    uL1_iv = xL_iv / rL_iv
    pts = [xL_iv, rL_iv, xR_iv]
    coeffs = [-wL_iv, iv.mpf(2) * wL_iv * uL1_iv, wR_iv]

    def ell_J_sym(th):
        return IV_HALF * (sum(c * iv_phi(th, p) for c, p in zip(coeffs, pts)) + sum(c * iv_phi(IV_ONE - th, p) for c, p in zip(coeffs, pts)))

    def ell_J_sym_pp(th):
        return IV_HALF * (sum(c * iv_phi_pp(th, p) for c, p in zip(coeffs, pts)) + sum(c * iv_phi_pp(IV_ONE - th, p) for c, p in zip(coeffs, pts)))

    v_opt = ell_J_sym(a_iv)
    # By symmetry, it suffices to check [0, 1/2]!
    L_nbhd = Fraction(14, 100)  # 0.14
    R_nbhd = Fraction(24, 100)  # 0.24
    assert frac_to_iv(L_nbhd).b < a_iv.a and a_iv.b < frac_to_iv(R_nbhd).a
    n_c, min_c = certify_positive_1d(ell_J_sym_pp, L_nbhd, R_nbhd)
    n_l, min_l = certify_positive_1d(lambda th: ell_J_sym(th) - v_opt, Fraction(0), L_nbhd)
    n_r, min_r = certify_positive_1d(lambda th: ell_J_sym(th) - v_opt, R_nbhd, Fraction(1, 2))
    print(f"  [BINARY UNIQUENESS CERTIFIED] F_J: ell'' >= {mp.nstr(min_c, 5)} on [0.14, 0.24]; min gap outside >= {mp.nstr(min(min_l, min_r), 5)}")

    # Now same Krawczyk + Binary Uniqueness for GLN F_GK AND for F_{GK, lam*}!
    def certify_gk_family(label, sol, lam_f):
        g00, g10, r0, xL0, xR0, bR0 = [mp.mpf(v) for v in sol]
        lam_iv = frac_to_iv(lam_f)
        oml = IV_ONE - lam_iv
        opl = IV_ONE + lam_iv

        def eval_FJ_GK(z_iv):
            n = 6
            dz = [Dual(z_iv[i], [IV_ONE if j == i else IV_ZERO for j in range(n)]) for i in range(n)]
            g0, g1, rL, xL, xR, bR = dz
            one = d_const(IV_ONE, n)
            half = d_const(IV_HALF, n)
            d1 = lambda t: d_IG(t, g0, g1) - d_IY(t)
            d1p = lambda t: d_IGp(t, g0, g1) - d_IYp(t)
            s1 = d1(rL) / rL
            phiL = lambda t: d1(t) * (-IV_HALF * oml) + s1 * t
            phiLp = lambda t: d1p(t) * (-IV_HALF * oml) + s1
            phiR = lambda t: d1(t) * (IV_HALF * opl)
            phiRp = lambda t: d1p(t) * (IV_HALF * opl)
            db = lambda t: d_IG(one - t, g0, g1) * (IV_HALF * oml) - d_IG(t, g0, g1) * (IV_HALF * opl)
            dbp = lambda t: d_IGp(one - t, g0, g1) * (-IV_HALF * oml) - d_IGp(t, g0, g1) * (IV_HALF * opl)
            wL = (xR - half) / (xR - xL)
            wR = (half - xL) / (xR - xL)
            uL1 = xL / rL
            uB1 = half / bR
            dG0 = lambda t: (one - t) * (d_hp((one - t) * g0 + t * g1) - d_hp(g0))
            dG1 = lambda t: t * (d_hp((one - t) * g0 + t * g1) - d_hp(g1))
            res = [
                d1p(rL) - s1,
                phiLp(xL) - phiRp(xR),
                phiLp(xL) * (xR - xL) - (phiR(xR) - phiL(xL)),
                dbp(bR) * bR - db(bR),
                -(wL * dG0(xL)) * oml + (wL * uL1 * dG0(rL)) * iv.mpf(2) + (wR * dG0(xR)) * opl + uB1 * (dG0(one - bR) * oml - dG0(bR) * opl),
                -(wL * dG1(xL)) * oml + (wL * uL1 * dG1(rL)) * iv.mpf(2) + (wR * dG1(xR)) * opl + uB1 * (dG1(one - bR) * oml - dG1(bR) * opl),
            ]
            return [r.v for r in res], [r.d for r in res]

        Z_GK, ratio_GK = run_krawczyk(eval_FJ_GK, [g00, g10, r0, xL0, xR0, bR0], mp.mpf("1e-22"))
        print(f"  [KRAWCZYK CERTIFIED] {label} exact root in box rad=1e-22 (contraction ratio={mp.nstr(ratio_GK, 4)})")

        g0_iv, g1_iv, rL_iv, xL_iv, xR_iv, bR_iv = Z_GK
        certify_exact_attainment(label, g0_iv, g1_iv, lam_iv, rL_iv, xL_iv, xR_iv, bR_iv)
        wL_iv = (xR_iv - IV_HALF) / (xR_iv - xL_iv)
        wR_iv = (IV_HALF - xL_iv) / (xR_iv - xL_iv)
        uL1_iv = xL_iv / rL_iv
        uB1_iv = IV_HALF / bR_iv
        pts_g = [xL_iv, rL_iv, xR_iv, IV_ONE - bR_iv, bR_iv]
        c_g = [-wL_iv * oml, iv.mpf(2) * wL_iv * uL1_iv, wR_iv * opl, uB1_iv * oml, -uB1_iv * opl]
        th0_iv = g0_iv / (g0_iv + g1_iv)
        th1_iv = (IV_ONE - g0_iv) / (iv.mpf(2) - g0_iv - g1_iv)

        ell_g = lambda th: sum(c * iv_phi(th, p) for c, p in zip(c_g, pts_g))
        ell_g_pp = lambda th: sum(c * iv_phi_pp(th, p) for c, p in zip(c_g, pts_g))
        v0_iv = ell_g(th0_iv)
        v1_iv = ell_g(th1_iv)
        sl_iv = (v1_iv - v0_iv) / (th1_iv - th0_iv)
        line_g = lambda th: v0_iv + sl_iv * (th - th0_iv)

        # Certify ell'' > 0 on [0.13, 0.23] (around th0 ~ 0.179) and [0.75, 0.85] (around th1 ~ 0.800)
        # and ell(th) - line(th) > 0 outside!
        I0 = (Fraction(13, 100), Fraction(23, 100))
        I1 = (Fraction(75, 100), Fraction(85, 100))
        assert frac_to_iv(I0[0]).b < th0_iv.a and th0_iv.b < frac_to_iv(I0[1]).a
        assert frac_to_iv(I1[0]).b < th1_iv.a and th1_iv.b < frac_to_iv(I1[1]).a
        _, mc0 = certify_positive_1d(ell_g_pp, I0[0], I0[1])
        _, mc1 = certify_positive_1d(ell_g_pp, I1[0], I1[1])
        _, mg0 = certify_positive_1d(lambda th: ell_g(th) - line_g(th), Fraction(0), I0[0])
        _, mg1 = certify_positive_1d(lambda th: ell_g(th) - line_g(th), I0[1], I1[0])
        _, mg2 = certify_positive_1d(lambda th: ell_g(th) - line_g(th), I1[1], Fraction(1))
        print(f"  [BINARY UNIQUENESS CERTIFIED] {label}: ell'' >= {mp.nstr(min(mc0, mc1), 5)} on [0.13,0.23]U[0.75,0.85]; min gap outside >= {mp.nstr(min(mg0, mg1, mg2), 5)}")

    return certify_gk_family


def main():
    t0 = time.time()
    print("Discovering 40-digit chord optima (witness generation)...")
    solJ, solGK, solN = discover_optima()
    aJ, rLJ, xLJ, xRJ = solJ
    g0G, g1G, rLG, xLG, xRG, bRG = solGK
    g0N, g1N, lamN, rLN, xLN, xRN, bRN = solN

    # Fix exact rational channel parameters (18-digit rationals)
    aJ_f = to_exact_frac(aJ, 10**18)
    g0G_f, g1G_f = to_exact_frac(g0G, 10**18), to_exact_frac(g1G, 10**18)
    g0N_f, g1N_f, lamN_f = to_exact_frac(g0N, 10**18), to_exact_frac(g1N, 10**18), to_exact_frac(lamN, 10**18)

    print("\n=== PART 1: CERTIFIED 15+ DIGIT UPPER BOUNDS (120-bit mpmath.iv) ===")
    ub_J = certify_upper_bound("Geng F_J (exact rational BSC)", aJ_f, Fraction(1) - aJ_f, Fraction(0), rLJ, xLJ, xRJ, None, has_b=False)
    ub_GK = certify_upper_bound("GLN F_GK (exact rational G, K=mirror)", g0G_f, g1G_f, Fraction(0), rLG, xLG, xRG, bRG, has_b=True)
    ub_NEW = certify_upper_bound("NEW F_{GK, lam*} (exact rational G, K, lam)", g0N_f, g1N_f, lamN_f, rLN, xLN, xRN, bRN, has_b=True)

    print("\n=== PART 2: CERTIFIED 15+ DIGIT INFINITE-DIMENSIONAL KKT LOWER BOUNDS ===")
    th0G = g0G / (g0G + g1G)
    th1G = (1 - g0G) / (2 - g0G - g1G)
    th0N = g0N / (g0N + g1N)
    th1N = (1 - g0N) / (2 - g0N - g1N)

    lb_J = certify_kkt_lower_bound("inf_{all J} F_J(1/2)", Fraction(0), rLJ, xLJ, xRJ, None, [aJ], sym=True)
    lb_GK = certify_kkt_lower_bound("inf_{all G,K} F_GK(1/2)", Fraction(0), rLG, xLG, xRG, bRG, [th0G, th1G], sym=False)
    lb_NEW = certify_kkt_lower_bound("inf_{all G,K} F_{GK, lam*}(1/2)", lamN_f, rLN, xLN, xRN, bRN, [th0N, th1N], sym=False)

    # STRICT SEPARATION CHECKS!
    assert lb_J <= ub_J
    assert lb_GK <= ub_GK
    assert lb_NEW <= ub_NEW
    assert ub_NEW < lb_GK, f"Strict improvement failed! ub_NEW={ub_NEW} vs lb_GK={lb_GK}"
    assert ub_GK < lb_J

    print("\n=== PART 3: CERTIFIED EXACT BINARY-ALPHABET UNIQUENESS (KRAWCZYK + STRICT CONVEXITY) ===")
    cert_gk = certify_krawczyk_and_uniqueness_FJ(solJ)
    cert_gk("GLN F_GK", solGK, Fraction(0))
    # Re-solve 6-var optimum at EXACT rational lamN_f for Krawczyk!
    ln2 = mp.log(2)
    h = lambda x: mp.mpf(0) if (x <= 0 or x >= 1) else (-x * mp.log(x) - (1 - x) * mp.log(1 - x)) / ln2
    hp = lambda x: mp.log((1 - x) / x) / ln2
    IY = lambda t: h(t / 2) - t
    IYp = lambda t: mp.mpf("0.5") * hp(t / 2) - 1
    IG = lambda t, g0, g1: h((1 - t) * g0 + t * g1) - (1 - t) * h(g0) - t * h(g1)
    IGp = lambda t, g0, g1: (g1 - g0) * hp((1 - t) * g0 + t * g1) + h(g0) - h(g1)
    dIG_dg0 = lambda t, g0, g1: (1 - t) * (hp((1 - t) * g0 + t * g1) - hp(g0))
    dIG_dg1 = lambda t, g0, g1: t * (hp((1 - t) * g0 + t * g1) - hp(g1))
    lam_mp = mp.mpf(lamN_f.numerator) / mp.mpf(lamN_f.denominator)
    def eqs_NEW_fixed_lam(g0, g1, rL, xL, xR, bR):
        d1 = lambda t: IG(t, g0, g1) - IY(t); d1p = lambda t: IGp(t, g0, g1) - IYp(t)
        s1 = d1(rL) / rL
        phiL = lambda t: -mp.mpf("0.5")*(1-lam_mp)*d1(t) + s1*t; phiLp = lambda t: -mp.mpf("0.5")*(1-lam_mp)*d1p(t) + s1
        phiR = lambda t: mp.mpf("0.5")*(1+lam_mp)*d1(t); phiRp = lambda t: mp.mpf("0.5")*(1+lam_mp)*d1p(t)
        db = lambda t: mp.mpf("0.5")*(1-lam_mp)*IG(1-t, g0, g1) - mp.mpf("0.5")*(1+lam_mp)*IG(t, g0, g1)
        dbp = lambda t: -mp.mpf("0.5")*(1-lam_mp)*IGp(1-t, g0, g1) - mp.mpf("0.5")*(1+lam_mp)*IGp(t, g0, g1)
        wL = (xR - mp.mpf("0.5"))/(xR - xL); wR = (mp.mpf("0.5") - xL)/(xR - xL); uL1 = xL/rL; uB1 = mp.mpf("0.5")/bR
        return (
            d1p(rL)-s1, phiLp(xL)-phiRp(xR), phiLp(xL)*(xR-xL)-(phiR(xR)-phiL(xL)), dbp(bR)*bR-db(bR),
            -wL*(1-lam_mp)*dIG_dg0(xL,g0,g1)+2*wL*uL1*dIG_dg0(rL,g0,g1)+wR*(1+lam_mp)*dIG_dg0(xR,g0,g1)+uB1*((1-lam_mp)*dIG_dg0(1-bR,g0,g1)-(1+lam_mp)*dIG_dg0(bR,g0,g1)),
            -wL*(1-lam_mp)*dIG_dg1(xL,g0,g1)+2*wL*uL1*dIG_dg1(rL,g0,g1)+wR*(1+lam_mp)*dIG_dg1(xR,g0,g1)+uB1*((1-lam_mp)*dIG_dg1(1-bR,g0,g1)-(1+lam_mp)*dIG_dg1(bR,g0,g1)),
        )
    solN6 = mp.findroot(eqs_NEW_fixed_lam, (g0N, g1N, rLN, xLN, xRN, bRN))
    cert_gk("NEW F_{GK, lam*} (fixed lam*)", solN6, lamN_f)

    print("\n" + "=" * 78)
    print("SUMMARY OF CERTIFIED 140-BIT INTERVAL THEOREMS ON W_BSSC:")
    print(f"  1. inf_{{all J}}    F_J(1/2)         in [{mp.nstr(lb_J, 18)}, {mp.nstr(ub_J, 18)}]")
    print(f"     (width = {mp.nstr(ub_J - lb_J, 4)}; uniquely attained at binary BSC(alpha*))")
    print(f"  2. inf_{{all G,K}}  F_GK(1/2)        in [{mp.nstr(lb_GK, 18)}, {mp.nstr(ub_GK, 18)}]")
    print(f"     (width = {mp.nstr(ub_GK - lb_GK, 4)}; uniquely attained at binary (G*, mirror))")
    print(f"  3. NEW F_{{GK,lam*}}(1/2)            in [{mp.nstr(lb_NEW, 18)}, {mp.nstr(ub_NEW, 18)}]")
    print(f"     (width = {mp.nstr(ub_NEW - lb_NEW, 4)}; uniquely attained at binary (G_new*, mirror))")
    print(f"  4. CERTIFIED STRICT IMPROVEMENT BELOW ENTIRE GLN FAMILY:")
    print(f"     C_sum(W_BSSC) <= {mp.nstr(ub_NEW, 16)} < {mp.nstr(lb_GK, 16)} <= inf_{{all G,K}} F_GK(1/2)")
    print(f"     Certified gap: >= {mp.nstr(lb_GK - ub_NEW, 8)} bits!")
    print(f"  Exact rational parameters for new bound:")
    print(f"     g0  = {g0N_f.numerator} / {g0N_f.denominator}")
    print(f"     g1  = {g1N_f.numerator} / {g1N_f.denominator}")
    print(f"     lam = {lamN_f.numerator} / {lamN_f.denominator}")
    print(f"Total elapsed time: {time.time() - t0:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
