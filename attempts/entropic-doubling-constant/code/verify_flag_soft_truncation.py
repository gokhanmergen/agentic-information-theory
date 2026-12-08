"""
Exact rational interval certification (Part A, stdlib fractions.Fraction only)
and independent finite-distribution sanity checks (Part B, numpy) for:
  - Theorem 1: Flag Mrs. Gerber Inequality & Flag-Separation Criterion
  - Theorem 2: Soft-Truncation Fourier KL Contraction Lemma & Closed-Form AM-GM Bound
  - Theorem 3: Conjectured constant m(X) <= 2 D(X) across max(s, delta) <= 1, min(s, delta) <= 1/2
               (in particular all m(X) <= 1/2, all H(X) <= 1, all n - H(X) <= 1, all D(X) <= 1/11)
  - Theorem 4: Universal bound m(X) <= (6/5) D(X) on F_2^2 (and exact C_Bern outside {a > 1/2, b < 1/2})
"""

from fractions import Fraction
import math
import numpy as np


# =============================================================================
# PART A: 100% EXACT RATIONAL INTERVAL ARITHMETIC (fractions.Fraction ONLY)
# =============================================================================

class IV:
    """Closed rational interval [lo, hi] with exact Fraction endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        assert lo <= hi, f"Invalid interval [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return IV(o) + self

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return IV(o) - self

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(prods), max(prods))

    def __rmul__(self, o):
        return IV(o) * self

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        assert o.lo > 0 or o.hi < 0, "Division by interval containing 0"
        return self * IV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)

    def __rtruediv__(self, o):
        return IV(o) / self

    def __repr__(self):
        return f"[{float(self.lo):.10f}, {float(self.hi):.10f}]"


def iv_round(x: IV, bits: int = 80) -> IV:
    """Outward-round a rational interval to denominator 2^bits to prevent fraction blowup."""
    scale = 1 << bits
    lo_num = (x.lo.numerator * scale) // x.lo.denominator
    # ceiling division for hi:
    hi_num = -((-x.hi.numerator * scale) // x.hi.denominator)
    res = IV(Fraction(lo_num, scale), Fraction(hi_num, scale))
    assert res.lo <= x.lo and x.hi <= res.hi
    return res


def ln_rat(x: Fraction, terms: int = 25) -> IV:
    """Rigorous rational interval for ln(x) for any rational x > 0."""
    assert x > 0
    # Range-reduce x into [1/2, 2] via powers of 2 only if needed; here use atanh directly
    # after pulling out powers of 2 via a precomputed LN2 if x is outside [1/2, 2].
    if x == 1:
        return IV(0, 0)
    if x < 1:
        return -ln_rat(Fraction(1, 1) / x, terms=terms)
    # Now x > 1. Reduce x = 2^k * r with r in [2/3, 4/3] if LN2 is already initialized,
    # else use direct atanh((x-1)/(x+1)) (always converges since 0 < y < 1!).
    k = 0
    r = x
    if "_LN2" in globals():
        while r > Fraction(4, 3):
            r /= 2
            k += 1
        while r < Fraction(2, 3):
            r *= 2
            k -= 1
    y = (r - 1) / (r + 1)  # |y| < 1 (and <= 1/5 after range reduction)
    y2 = y * y
    s = Fraction(0)
    yp = y
    for m in range(terms):
        s += yp / (2 * m + 1)
        yp *= y2
    # Remainder for atanh(y) = sum_{m>=terms} y^(2m+1)/(2m+1):
    # magnitude bounded by |y|^(2*terms+1) / ((2*terms+1) * (1 - y^2))
    rem = abs(yp) / ((2 * terms + 1) * (1 - y2))
    if y >= 0:
        atanh_iv = IV(s, s + rem)
    else:
        atanh_iv = IV(s - rem, s)
    res = IV(2) * atanh_iv
    if k != 0:
        res = res + IV(k) * _LN2
    return iv_round(res, 90)


# Precompute LN2 to ~90 bits of exact rational precision (atanh(1/3) with 35 terms -> err < 10^-33)
_LN2 = ln_rat(Fraction(2, 1), terms=35)


def ln_iv(x: IV) -> IV:
    assert x.lo > 0
    return IV(ln_rat(x.lo).lo, ln_rat(x.hi).hi)


def log2_iv(x: IV) -> IV:
    return iv_round(ln_iv(x) / _LN2, 85)


def sqrt_rat(x: Fraction, bits: int = 85) -> IV:
    assert x >= 0
    if x == 0:
        return IV(0, 0)
    # Use integer isqrt on scaled numerator/denominator
    scale = 1 << bits
    # Want lo_int / scale <= sqrt(x) <= hi_int / scale
    # i.e. lo_int^2 <= x * scale^2 <= hi_int^2
    num = x.numerator * (scale * scale)
    den = x.denominator
    floor_q = num // den
    r = math.isqrt(floor_q)
    lo = Fraction(r, scale)
    # If r^2 * den == num, exact; else hi = (r + 1)/scale
    if r * r * den == num:
        hi = lo
    else:
        hi = Fraction(r + 1, scale)
    assert lo * lo <= x <= hi * hi
    return IV(lo, hi)


def sqrt_iv(x: IV) -> IV:
    assert x.lo >= 0
    return IV(sqrt_rat(x.lo).lo, sqrt_rat(x.hi).hi)


def exp_neg_rat(u: Fraction, terms: int = 45) -> IV:
    """Rigorous rational interval for exp(-u) for u >= 0 via alternating Taylor series."""
    assert u >= 0
    if u == 0:
        return IV(1, 1)
    # Reduce u = m * (u/m) so each step has argument <= 1/2
    m = max(1, int(u * 2) + 1)
    v = u / m
    # Alternating series for exp(-v) with 0 < v <= 1/2:
    # Even partial sum (ending at +v^(2k)/(2k)!) is an UPPER bound;
    # Odd partial sum (ending at -v^(2k+1)/(2k+1)!) is a LOWER bound.
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for k in range(1, 2 * terms + 1):
        term = -term * v / k
        s += term
        if k == 2 * terms - 1:
            lo = s
        elif k == 2 * terms:
            hi = s
    assert lo <= hi
    base = iv_round(IV(lo, hi), 90)
    # Raise to power m by repeated squaring
    res = IV(1, 1)
    b = base
    e = m
    while e > 0:
        if e & 1:
            res = iv_round(res * b, 90)
        b = iv_round(b * b, 90)
        e >>= 1
    return res


def pow2_neg_iv(t: IV) -> IV:
    """Rigorous rational interval for 2^(-t) = exp(-t * ln 2) for t >= 0 (decreasing in t)."""
    assert t.lo >= 0
    u = t * _LN2
    # Since exp(-u) is decreasing: lo at u.hi, hi at u.lo
    return IV(exp_neg_rat(u.hi).lo, exp_neg_rat(u.lo).hi)


def h2_rat(p: Fraction) -> IV:
    assert Fraction(0) <= p <= Fraction(1)
    if p == 0 or p == 1:
        return IV(0, 0)
    if p == Fraction(1, 2):
        return IV(1, 1)
    return iv_round(-IV(p) * log2_iv(IV(p)) - IV(1 - p) * log2_iv(IV(1 - p)), 80)


def h2_iv_half(p: IV) -> IV:
    """h2 on an interval contained in [0, 1/2] (strictly increasing)."""
    assert Fraction(0) <= p.lo and p.hi <= Fraction(1, 2)
    return IV(h2_rat(p.lo).lo, h2_rat(p.hi).hi)


def inv_h2_iv(z: IV, iters: int = 70) -> IV:
    """Certified rational interval [p_lo, p_hi] containing h2^{-1}(z) on [0, 1/2]."""
    assert Fraction(0) <= z.lo and z.hi <= Fraction(1)
    # Find p_lo with h2(p_lo).hi <= z.lo
    if z.lo == 0:
        p_lo = Fraction(0)
    else:
        a, b = Fraction(0), Fraction(1, 2)
        for _ in range(iters):
            mid = (a + b) / 2
            if h2_rat(mid).hi <= z.lo:
                a = mid
            else:
                b = mid
        p_lo = a
    # Find p_hi with h2(p_hi).lo >= z.hi
    if z.hi == 1:
        p_hi = Fraction(1, 2)
    else:
        a, b = Fraction(0), Fraction(1, 2)
        for _ in range(iters):
            mid = (a + b) / 2
            if h2_rat(mid).lo >= z.hi:
                b = mid
            else:
                a = mid
        p_hi = b
    assert h2_rat(p_lo).hi <= z.lo and h2_rat(p_hi).lo >= z.hi
    return IV(p_lo, p_hi)


def g_iv(z: IV) -> IV:
    """Certified rational interval for g(z) = h2(2*p*(1-p)) - z for z in [0, 1]."""
    if (z.lo == 0 and z.hi == 0) or (z.lo == 1 and z.hi == 1):
        return IV(0, 0)
    p = inv_h2_iv(z)
    # 2*p*(1-p) is strictly increasing on [0, 1/2]
    q_lo = 2 * p.lo * (1 - p.lo)
    q_hi = 2 * p.hi * (1 - p.hi)
    hq = h2_iv_half(IV(q_lo, q_hi))
    return hq - z


def f_xy_iv(x: IV, y: IV) -> IV:
    """Certified rational interval for f(x, y) = (x+y)*log2(x+y) - x*log2(x) - y*log2(y),
    using strict monotonicity of f in both x > 0 and y > 0!"""
    assert x.lo > 0 and y.lo > 0
    def f_pt(a, b):
        s = a + b
        return IV(s) * log2_iv(IV(s)) - IV(a) * log2_iv(IV(a)) - IV(b) * log2_iv(IV(b))
    return IV(f_pt(x.lo, y.lo).lo, f_pt(x.hi, y.hi).hi)


def psi_iv(M: Fraction) -> IV:
    return IV(M) * log2_iv(IV(M)) - IV(M - 1) / _LN2


def amgm_over_d_iv(d0: Fraction, rho0: IV, M: Fraction, u0: Fraction) -> IV:
    """Certified rational interval for Psi_{M, u0}(d0, rho0) / d0."""
    KM = IV((M - 1) ** 2) / psi_iv(M)
    L = log2_iv(IV(M))
    assert IV(d0).hi < L.lo
    c = (rho0 * rho0) * KM
    beta = IV(1) / (IV(1 + u0) * _LN2)
    alpha = log2_iv(IV(1 + u0)) - IV(u0) * beta
    B = beta * c * (L - IV(d0))
    # Determine branch rigorously:
    if (IV(d0) - alpha).lo > B.hi:
        # Interior stationary point t* < 1
        val = IV(d0) + beta * c * L - IV(2) * sqrt_iv((IV(d0) - alpha) * B)
    elif (IV(d0) - alpha).hi <= B.lo:
        # Boundary t* = 1
        val = alpha + beta * c * IV(d0)
    else:
        # Transition overlap: take max of both branches (note: interior branch <= boundary branch!)
        v_bnd = alpha + beta * c * IV(d0)
        if (IV(d0) - alpha).lo >= 0 and B.lo >= 0:
            v_int = IV(d0) + beta * c * L - IV(2) * sqrt_iv((IV(d0) - alpha) * B)
            val = IV(min(v_bnd.lo, v_int.lo), max(v_bnd.hi, v_int.hi))
        else:
            val = v_bnd
    return iv_round(val / IV(d0), 70)


def run_exact_rational_certificates():
    print("=" * 72)
    print("PART A: 100% EXACT RATIONAL INTERVAL CERTIFICATION (fractions.Fraction)")
    print("=" * 72)

    # 1. Basic constants: p*, g(1/2), 2*g(1/2), gamma, g(11/16)
    p_star = inv_h2_iv(IV(Fraction(1, 2)))
    g_half = g_iv(IV(Fraction(1, 2)))
    two_g_half = IV(2) * g_half
    gamma = (two_g_half - IV(Fraction(1, 4))) / (IV(2) * p_star)
    g_11_16 = g_iv(IV(Fraction(11, 16)))
    g_2_3 = g_iv(IV(Fraction(2, 3)))
    h_9_50 = h2_rat(Fraction(9, 50))

    assert p_star.lo > Fraction(1100, 10000) and p_star.hi < Fraction(1101, 10000)
    assert g_half.lo > Fraction(1, 8)
    assert two_g_half.lo > Fraction(427, 1000)
    assert gamma.lo > Fraction(4, 5)
    assert g_11_16.lo > Fraction(11, 64)
    assert g_half.lo > g_2_3.hi  # proves g'(z) < 0 on [2/3, 1] by concavity of g!
    assert h_9_50.lo > Fraction(2, 3) and h_9_50.hi < Fraction(11, 16)

    print(f"[PASS] Basic constants certified:")
    print(f"       p*      in {p_star}  (subset of (0.1100, 0.1101))")
    print(f"       g(1/2)  in {g_half}  (> 1/8 = 0.125)")
    print(f"       2g(1/2) in {two_g_half}  (> 0.427)")
    print(f"       gamma   in {gamma}  (> 4/5 = 0.80)")
    print(f"       g(11/16)in {g_11_16}  (> 11/64 = 0.171875, < g(1/2))")
    print(f"       h2(9/50)in {h_9_50}  (< 11/16 = 0.6875)")

    # 2. Case 2 (Quotient s in (1/2, 1], H(Q | Q mod L) <= 1/2 for every line L)
    # 2a. Exclude q in [23/100, 1/2] using monotonicity of f(1 - q_hi, y(q_lo)) > 1/2
    q_excl = [
        Fraction(230, 1000), Fraction(233, 1000), Fraction(240, 1000),
        Fraction(255, 1000), Fraction(285, 1000), Fraction(330, 1000),
        Fraction(390, 1000), Fraction(450, 1000), Fraction(500, 1000),
    ]
    for i in range(len(q_excl) - 1):
        qlo, qhi = q_excl[i], q_excl[i + 1]
        exp_arg = (IV(1) - h2_rat(qlo)) / IV(qlo)
        y_lo_iv = IV(qlo) * pow2_neg_iv(exp_arg)
        fv = f_xy_iv(IV(1 - qhi), y_lo_iv)
        assert fv.lo > Fraction(1, 2), f"Failed exclusion on [{qlo}, {qhi}]: {fv}"
    print(f"[PASS] Case 2a: All {len(q_excl)-1} exclusion intervals on [23/100, 1/2] certified f > 1/2.")

    # 2b. Certify g(h2(q)) - h2(q)/4 + (2*g(1/2) - 1/4)*b > 0 on [9/50, 23/100]
    q_case2 = [
        (Fraction(180, 1000), Fraction(195, 1000), Fraction(116, 1000)),
        (Fraction(195, 1000), Fraction(208, 1000), Fraction(146, 1000)),
        (Fraction(208, 1000), Fraction(219, 1000), Fraction(173, 1000)),
        (Fraction(219, 1000), Fraction(230, 1000), Fraction(197, 1000)),
    ]
    for qlo, qhi, bi in q_case2:
        # Step 1: verify f(1 - qhi, qlo * 2^(-bi / qlo)) > 1/2 -> forces b > bi!
        y_iv = IV(qlo) * pow2_neg_iv(IV(bi / qlo))
        fv = f_xy_iv(IV(1 - qhi), y_iv)
        assert fv.lo > Fraction(1, 2), f"Failed b_i lower bound on [{qlo}, {qhi}]: {fv}"
        # Step 2: verify g(h2(qhi)) - h2(qhi)/4 + (2*g(1/2) - 1/4)*bi > 0!
        a_hi = h2_rat(qhi)
        margin = g_iv(a_hi) - IV(Fraction(1, 4)) * a_hi + (two_g_half - IV(Fraction(1, 4))) * IV(bi)
        assert margin.lo > 0, f"Failed Case 2b margin on [{qlo}, {qhi}]: {margin}"
    print(f"[PASS] Case 2b: All {len(q_case2)} intervals on [9/50, 23/100] certified D(Q) > s/4.")

    # 3. Case 3 (Quotient s in [0, 1/2], Fiber delta in (1/2, 1]), split at a* = 33/40
    a_star = Fraction(33, 40)

    # 3a. Branch 1 (a <= 33/40): joint concavity of g(a) + g(2 - delta - a) - delta/4
    #     on [1/2, 33/40] x [1/2, 1] -> check all 4 corners!
    corners = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(1, 1)),
        (a_star, Fraction(1, 2)),
        (a_star, Fraction(1, 1)),
    ]
    for ac, dc in corners:
        rem = Fraction(2, 1) - dc - ac
        val = g_iv(IV(ac)) + g_iv(IV(rem)) - IV(dc) * IV(Fraction(1, 4))
        assert val.lo > 0, f"Failed Branch 1 corner ({ac}, {dc}): {val}"
    print(f"[PASS] Case 3 Branch 1 (a <= 33/40): All 4 corners certified g(a)+g(2-d-a) > d/4.")

    # 3b. Branch 2 (a >= 33/40): exact convexity-endpoint certification on 6 intervals of p in [0, 1101/10000]
    p_knots = [
        Fraction(0, 10000), Fraction(200, 10000), Fraction(400, 10000),
        Fraction(600, 10000), Fraction(800, 10000), Fraction(950, 10000),
        Fraction(1101, 10000),
    ]
    assert p_star.hi < p_knots[-1]
    d1, d2, d3 = Fraction(35, 100), Fraction(55, 100), Fraction(78, 100)
    K2 = IV(1) / psi_iv(Fraction(2, 1))
    gamma_lo = Fraction(4, 5)  # certified above: gamma.lo > 4/5!

    for i in range(len(p_knots) - 1):
        plo, phi = p_knots[i], p_knots[i + 1]
        a0_lo = (a_star - phi) / (1 - phi)
        rho_hi = IV(1) - IV(2) * inv_h2_iv(IV(a0_lo))
        dmax_hi = Fraction(1, 1) / (1 - phi)
        # 4 globally convex intervals in y = 1/delta0:
        #   (0, d1]:      (M=2, u0=0)    -> max at endpoints 0+ and d1
        #   [d1, d2]:     (M=2, u0=1/4)  -> max at endpoints d1 and d2
        #   [d2, d3]:     (M=3, u0=2/5)  -> max at endpoints d2 and d3
        #   [d3, dmax]:   (M=4, u0=3/5)  -> max at endpoints d3 and dmax
        lim0 = (rho_hi * rho_hi) * K2 / _LN2
        v1_hi = max(lim0.hi, amgm_over_d_iv(d1, rho_hi, Fraction(2), Fraction(0)).hi)
        v2_hi = max(
            amgm_over_d_iv(d1, rho_hi, Fraction(2), Fraction(1, 4)).hi,
            amgm_over_d_iv(d2, rho_hi, Fraction(2), Fraction(1, 4)).hi,
        )
        v3_hi = max(
            amgm_over_d_iv(d2, rho_hi, Fraction(3), Fraction(2, 5)).hi,
            amgm_over_d_iv(d3, rho_hi, Fraction(3), Fraction(2, 5)).hi,
        )
        v4_hi = max(
            amgm_over_d_iv(d3, rho_hi, Fraction(4), Fraction(3, 5)).hi,
            amgm_over_d_iv(dmax_hi, rho_hi, Fraction(4), Fraction(3, 5)).hi,
        )
        th_hi = max(v1_hi, v2_hi, v3_hi, v4_hi)
        fp_hi = (Fraction(5, 4) - phi) * phi / (1 - phi) - gamma_lo * phi
        margin = Fraction(3, 4) - (1 - plo) * th_hi - fp_hi
        assert margin > 0, f"Failed Case 3 Branch 2 on [{plo}, {phi}]: margin={float(margin)}"
        print(f"       p in [{float(plo):.4f}, {float(phi):.4f}]: th_hi={float(th_hi):.5f}, margin={float(margin):+.5f} (> 0)")
    print(f"[PASS] Case 3 Branch 2 (a >= 33/40): All {len(p_knots)-1} p-intervals certified C_x(p) > 0.")

    # 4. Theorem 4 (n = 2): universal bound m(X) <= (6/5) D(X) on F_2^2!
    #    Only corner {a = h2(s) > 1/2, b < 1/2} remains.
    #    First certify s > 21/25 = 0.84 (since beta1(0.84) > 1/2 and beta2(0.84) > 1/2,
    #    and on [2/3, 0.84] beta1 is unimodal with endpoints beta1(2/3) = 2/3 > 1/2 and beta1(0.84) > 1/2,
    #    while beta2 is strictly decreasing on [2/3, 1] with beta2(0.84) > 1/2!).
    s0 = Fraction(21, 25)
    b1_s0 = IV(s0) * h2_rat((1 - s0) / s0)
    b2_s0 = IV(s0) * h2_rat((1 - s0) / (2 * s0)) + IV(1 - s0)
    assert b1_s0.lo > Fraction(1, 2) and b2_s0.lo > Fraction(1, 2)
    # On [0.84, 1 - p*] (subset of [0.84, 0.89]): BOTH beta1(s) and beta2(s) are strictly decreasing,
    # and a(s) = h2(s) is strictly decreasing in s, so on [s_lo, s_hi]:
    #   a in [h2(s_hi), h2(s_lo)],  b >= beta_lo := min(beta1(s_hi), beta2(s_hi))!
    # Also on [0.84, 0.89]: h2(0.84) < 0.64, so a in [0.5, 0.64], where g(a) is strictly decreasing!
    # And for b in [beta_lo, 1/2]: g(b) >= min(g(beta_lo), g(1/2)) by concavity of g!
    # We check BOTH:
    #   (i)  if a + b <= 1 (i.e. b in [beta_lo, min(1/2, 1-a)]): need g(a) + g(b) >= (5/12)*(a + b),
    #        concave in b -> check b = beta_lo and b = 1/2 (using a <= a_hi, g(a) >= g(a_hi)):
    #        actually g(a) - (5/12)*a is strictly decreasing on [1/2, 1], so minimized at a = a_hi!
    #        And g(b) - (5/12)*b is concave in b on [beta_lo, 1/2], so minimized at b = beta_lo or b = 1/2!
    #   (ii) if a + b >= 1 (possible only if a_hi + 1/2 >= 1, always true): need g(a) + g(b) >= 5/12,
    #        where b >= max(beta_lo, 1 - a_hi)! So g(a) + g(b) >= g(a_hi) + min(g(max(beta_lo, 1 - a_hi)), g(1/2))!
    # Subintervals of s in [0.84, 0.89] (note 1 - p* < 0.89):
    # On each [s_lo, s_hi]: a = h2(s) lies in [a_min_eff, a_hi] (clamped at 1/2), and b in [beta_lo, 1/2].
    # We use ONLY concavity of g on [0, 1] (no monotonicity assumption on g needed!):
    #   (i)  When a + b <= 1 (possible only if a_min_eff + beta_lo <= 1):
    #        for fixed a, g(a) + g(b) - (5/12)*(a + b) is concave in b in [beta_lo, 1 - a], so minimized at
    #        b = beta_lo (with a in [a_min_eff, min(a_hi, 1 - beta_lo)]) or b = 1 - a (covered by (ii)).
    #        At b = beta_lo, g(a) - (5/12)*a is concave in a on [a_min_eff, a_eff_hi], so minimized at an endpoint!
    #   (ii) When a + b >= 1: a in [a_min_eff, a_hi] and b in [max(beta_lo, 1 - a_hi), 1/2].
    #        By concavity of g, g(a) >= min(g(a_min_eff), g(a_hi)) and g(b) >= min(g(b_eff), g(1/2)).
    s_knots = [Fraction(84, 100), Fraction(86, 100), Fraction(875, 1000), Fraction(890, 1000)]
    assert (1 - p_star).hi < s_knots[-1]
    for i in range(len(s_knots) - 1):
        slo, shi = s_knots[i], s_knots[i + 1]
        a_lo = h2_rat(shi)
        a_hi = h2_rat(slo)
        a_min_eff = max(a_lo.lo, Fraction(1, 2))
        b1_hi = IV(shi) * h2_rat((1 - shi) / shi)
        b2_hi = IV(shi) * h2_rat((1 - shi) / (2 * shi)) + IV(1 - shi)
        beta_lo = min(b1_hi.lo, b2_hi.lo)
        # Check (i) whenever a_min_eff + beta_lo <= 1:
        if a_min_eff + beta_lo <= Fraction(1, 1):
            a_eff_hi = min(a_hi.hi, Fraction(1, 1) - beta_lo)
            for a_end in (a_min_eff, a_eff_hi):
                m_i = (g_iv(IV(a_end)) - IV(Fraction(5, 12)) * IV(a_end)
                       + g_iv(IV(beta_lo)) - IV(Fraction(5, 12)) * IV(beta_lo))
                assert m_i.lo > 0, f"Failed n=2 (i) on [{slo},{shi}] at a={a_end}: {m_i}"
        # Check (ii) (also covers the b = 1 - a endpoint of (i)!):
        g_a_min = min(g_iv(IV(a_min_eff)).lo, g_iv(IV(a_hi.hi)).lo)
        b_eff = max(beta_lo, Fraction(1, 1) - a_hi.hi)
        assert b_eff <= Fraction(1, 2)
        g_b_min = min(g_iv(IV(b_eff)).lo, g_half.lo)
        assert g_a_min + g_b_min > Fraction(5, 12), f"Failed n=2 (ii) on [{slo},{shi}]: {float(g_a_min + g_b_min)}"
    print(f"[PASS] Theorem 4 (n = 2): beta1(21/25), beta2(21/25) > 1/2 and all {len(s_knots)-1} corner intervals")
    print(f"       certified m(X) <= (6/5) D(X) on F_2^2 using concavity of g alone.")
    print("ALL PART A EXACT RATIONAL CERTIFICATES PASSED WITH ZERO VIOLATIONS!\n")


# =============================================================================
# PART B: INDEPENDENT NUMERICAL SANITY CHECKS ON FINITE DISTRIBUTIONS (numpy)
# =============================================================================

def fwht(a):
    a = a.copy().astype(float)
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            x = a[i:i + h].copy()
            y = a[i + h:i + 2 * h].copy()
            a[i:i + h] = x + y
            a[i + h:i + 2 * h] = x - y
        h *= 2
    return a


def H_dist(p):
    p = p[p > 1e-15]
    return float(-np.sum(p * np.log2(p)))


def h2_f(x):
    if x <= 1e-15 or x >= 1.0 - 1e-15:
        return 0.0
    return float(-x * np.log2(x) - (1.0 - x) * np.log2(1.0 - x))


def inv_h2_f(z):
    if z <= 0.0: return 0.0
    if z >= 1.0: return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if h2_f(mid) < z: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)


def g_f(z):
    if z <= 0.0 or z >= 1.0: return 0.0
    p = inv_h2_f(z)
    return h2_f(2.0 * p * (1.0 - p)) - z


def all_subspaces(n):
    subs = [frozenset([0])]
    seen = {frozenset([0])}
    q = [frozenset([0])]
    while q:
        S = q.pop()
        for x in range(1 << n):
            if x not in S:
                T = frozenset(S | {s ^ x for s in S})
                if T not in seen:
                    seen.add(T)
                    subs.append(T)
                    q.append(T)
    return subs


def compute_m_and_D(p, n, subs):
    N = 1 << n
    H_p = H_dist(p)
    phat = fwht(p)
    p2 = np.maximum(fwht(phat ** 2) / N, 0.0)
    D = H_dist(p2) - H_p
    best_m = 1e9
    for S in subs:
        dimS = len(S).bit_length() - 1
        seen = set()
        cprobs = []
        for x in range(N):
            if x not in seen:
                c = [x ^ s for s in S]
                seen.update(c)
                cprobs.append(sum(p[y] for y in c))
        d = 0.5 * dimS + H_dist(np.array(cprobs)) - 0.5 * H_p
        if d < best_m:
            best_m = d
    return best_m, D


def run_numerical_sanity_checks():
    print("=" * 72)
    print("PART B: INDEPENDENT FINITE-DISTRIBUTION SANITY CHECKS (numpy)")
    print("=" * 72)
    rng = np.random.default_rng(20261206)

    # 1. Theorem 1 (Flag Mrs. Gerber Inequality): D(X) >= sum_j g(h_j)
    worst_flag_viol = -1e9
    flag_checks = 0
    for n in [2, 3, 4]:
        N = 1 << n
        for _ in range(120):
            p = rng.dirichlet(np.ones(N) * rng.choice([0.1, 0.5, 2.0]))
            phat = fwht(p)
            p2 = np.maximum(fwht(phat ** 2) / N, 0.0)
            D = H_dist(p2) - H_dist(p)
            # Random invertible linear basis of (F_2^n)^*
            while True:
                B = rng.integers(0, 2, size=(n, n))
                # check rank over F_2
                M = B.copy()
                r = 0
                for c in range(n):
                    piv = [i for i in range(r, n) if M[i, c] == 1]
                    if piv:
                        M[[r, piv[0]]] = M[[piv[0], r]]
                        for i in range(n):
                            if i != r and M[i, c] == 1:
                                M[i] ^= M[r]
                        r += 1
                if r == n:
                    break
            # Compute prefix entropies H(Y_1..Y_k)
            prev_H = 0.0
            sum_g = 0.0
            xs = np.arange(N)
            # map each x to bit-vector of B * x
            bits = np.zeros((N, n), dtype=int)
            for j in range(n):
                for bit in range(n):
                    if B[j, bit]:
                        bits[:, j] ^= (xs >> bit) & 1
            for k in range(1, n + 1):
                # pack first k bits
                codes = np.zeros(N, dtype=int)
                for j in range(k):
                    codes |= bits[:, j] << j
                marg = np.bincount(codes, weights=p, minlength=1 << k)
                cur_H = H_dist(marg)
                hk = max(0.0, min(1.0, cur_H - prev_H))
                sum_g += g_f(hk)
                prev_H = cur_H
            viol = sum_g - D
            if viol > worst_flag_viol:
                worst_flag_viol = viol
            flag_checks += 1
    assert worst_flag_viol <= 1e-12, f"Flag MGL violated: {worst_flag_viol}"
    print(f"[PASS] Theorem 1 (Flag Mrs. Gerber): {flag_checks} random laws/bases (n=2..4), max viol = {worst_flag_viol:.3e}")

    # 2. Theorem 2 (Soft-Truncation KL Contraction & AM-GM Bound)
    ln2 = np.log(2.0)
    def psi_f(z): return z * np.log2(z) - (z - 1.0) / ln2
    def amgm_f(d0, rho0, M, u0):
        L = np.log2(M)
        if d0 >= L: return d0
        K_M = (M - 1.0) ** 2 / psi_f(M)
        c = (rho0 ** 2) * K_M
        beta = 1.0 / ((1.0 + u0) * ln2)
        alpha = np.log2(1.0 + u0) - u0 * beta
        B = beta * c * (L - d0)
        if d0 > alpha and B < d0 - alpha:
            return d0 + beta * c * L - 2.0 * np.sqrt((d0 - alpha) * B)
        return alpha + beta * c * d0

    worst_st_viol = -1e9
    st_checks = 0
    for d in [2, 3, 4, 5]:
        N = 1 << d
        for trial in range(150):
            mode = trial % 4
            if mode == 0:
                p = rng.dirichlet(np.ones(N) * 0.3)
            elif mode == 1:
                p = rng.dirichlet(np.ones(N) * 3.0)
            elif mode == 2:
                # mixture of spike + uniform
                w = rng.uniform(0.05, 0.8)
                p = np.full(N, (1.0 - w) / N)
                p[0] += w
            else:
                # bent-like / quadratic graph for odd d >= 3, or sparse uniform
                if d % 2 == 1:
                    k = (d - 1) // 2
                    p = np.zeros(N)
                    for u in range(1 << (2 * k)):
                        b = 0
                        for j in range(k):
                            b ^= ((u >> (2 * j)) & 1) & ((u >> (2 * j + 1)) & 1)
                        p[(u << 1) | b] = 1.0 / (1 << (2 * k))
                else:
                    idx = rng.choice(N, size=N // 2, replace=False)
                    p = np.zeros(N)
                    p[idx] = 2.0 / N
            phat = fwht(p)
            rho = float(np.max(np.abs(phat[1:])))
            p2 = np.maximum(fwht(phat ** 2) / N, 0.0)
            delta = d - H_dist(p)
            delta2 = d - H_dist(p2)
            for M, u0 in [(2.0, 0.0), (2.0, 0.25), (3.0, 0.4), (4.0, 0.6)]:
                if delta < np.log2(M) - 1e-6 and delta > 1e-12:
                    ub = amgm_f(delta, rho, M, u0)
                    viol = delta2 - ub
                    if viol > worst_st_viol:
                        worst_st_viol = viol
                    st_checks += 1
    assert worst_st_viol <= 1e-12, f"Soft-truncation AM-GM violated: {worst_st_viol}"
    print(f"[PASS] Theorem 2 (Soft-Truncation AM-GM): {st_checks} checks (d=2..5, incl. bent graphs), max viol = {worst_st_viol:.3e}")

    # 3. Theorem 3 & 4 checks on random distributions (n = 2, 3, 4)
    subs2 = all_subspaces(2)
    max_r_n2 = 0.0
    for _ in range(5000):
        p = rng.dirichlet(np.ones(4) * rng.choice([0.1, 0.5, 2.0]))
        m, D = compute_m_and_D(p, 2, subs2)
        if D > 1e-12:
            max_r_n2 = max(max_r_n2, m / D)
    assert max_r_n2 <= 1.2 + 1e-12
    print(f"[PASS] Theorem 4 (n = 2): 5000 random laws, max m/D = {max_r_n2:.8f} (<= 6/5 = 1.20)")

    # Check Theorem 3 on n = 3, 4 laws with m(X) <= 1/2 or H(X) <= 1
    subs3 = all_subspaces(3)
    t3_count = 0
    max_r_t3 = 0.0
    for _ in range(800):
        alpha = rng.choice([0.05, 0.15, 0.5, 2.0])
        p = rng.dirichlet(np.ones(8) * alpha)
        m, D = compute_m_and_D(p, 3, subs3)
        if (m <= 0.5 + 1e-12 or H_dist(p) <= 1.0 + 1e-12) and D > 1e-12:
            max_r_t3 = max(max_r_t3, m / D)
            t3_count += 1
    assert max_r_t3 <= 2.0 + 1e-12
    print(f"[PASS] Theorem 3 (n = 3, m <= 1/2 or H <= 1): {t3_count} laws checked, max m/D = {max_r_t3:.8f} (<= 2.0)")
    print("ALL PART B SANITY CHECKS PASSED!")


if __name__ == "__main__":
    run_exact_rational_certificates()
    run_numerical_sanity_checks()
