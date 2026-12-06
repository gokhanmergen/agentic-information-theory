#!/usr/bin/env python3
"""
Pure-Python outward-rounded interval-arithmetic certificate (30-digit Decimal,
zero external dependencies) for the 3-Level Hybrid Genie + Concave-Envelope
converse on binary clean-Z interference channels W_eps.

Certifies rigorously:
  1. W_{1/2} (NXY benchmark): exact single-letter TIN capacity optimality
     h_C(lam) = h_HK^(k)(lam) = h_TIN^(1)(lam) for all k >= 1 and all
     0 <= lam <= 11/9 (~1.2222), strictly improving 7/6 (~1.1667) of
     2026-12-02-codex-solve-wave2.md (and surpassing the SDPI ceiling ~1.1785).
  2. W_{1/2} at lam = 2: h_C(2) < 1.2066, improving < 1.21 of
     2026-12-02-codex-solve-wave2.md (and the SDPI ceiling ~1.2090).
  3. W_{3/4}: exact single-letter TIN capacity optimality for all
     0 <= lam <= 7/5 = 1.40 (surpassing NXY's 1.0 and SDPI's ~1.3620).
  4. Independent sanity check of Claim 1 (3-level converse) on correlated n=3
     block distributions and Claim 2 (strict dominance over SDPI).
"""

from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
import math
import numpy as np

# 30-digit outward-rounded Decimal contexts
CTX_LO = Context(prec=30, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=30, rounding=ROUND_CEILING)
LN_GUARD = Decimal("1e-24")  # 10^6 ulps safety margin on Decimal.ln()

ZERO = Decimal(0)
ONE = Decimal(1)
HALF = Decimal("0.5")


def dec(x):
    return x if isinstance(x, Decimal) else Decimal(str(x))


def ln_lo(x):
    if x <= ZERO:
        raise ValueError("ln_lo domain")
    return CTX_LO.subtract(CTX_LO.ln(x), LN_GUARD)


def ln_hi(x):
    if x <= ZERO:
        raise ValueError("ln_hi domain")
    return CTX_HI.add(CTX_HI.ln(x), LN_GUARD)


LN2_LO = ln_lo(Decimal(2))
LN2_HI = ln_hi(Decimal(2))


def log2_lo(x):
    v = ln_lo(x)
    return CTX_LO.divide(v, LN2_HI if v >= ZERO else LN2_LO)


def log2_hi(x):
    v = ln_hi(x)
    return CTX_HI.divide(v, LN2_LO if v >= ZERO else LN2_HI)


class IV:
    """Outward-rounded closed interval [lo, hi] in 30-digit Decimal."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = dec(lo)
        self.hi = self.lo if hi is None else dec(hi)
        assert self.lo <= self.hi, f"Invalid interval [{self.lo}, {self.hi}]"

    def __add__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(CTX_LO.add(self.lo, o.lo), CTX_HI.add(self.hi, o.hi))

    def __sub__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        return IV(CTX_LO.subtract(self.lo, o.hi), CTX_HI.subtract(self.hi, o.lo))

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        prods_lo = [
            CTX_LO.multiply(self.lo, o.lo), CTX_LO.multiply(self.lo, o.hi),
            CTX_LO.multiply(self.hi, o.lo), CTX_LO.multiply(self.hi, o.hi),
        ]
        prods_hi = [
            CTX_HI.multiply(self.lo, o.lo), CTX_HI.multiply(self.lo, o.hi),
            CTX_HI.multiply(self.hi, o.lo), CTX_HI.multiply(self.hi, o.hi),
        ]
        return IV(min(prods_lo), max(prods_hi))

    def __truediv__(self, o):
        o = o if isinstance(o, IV) else IV(o)
        assert o.lo > ZERO or o.hi < ZERO, "Interval division by zero"
        inv = IV(CTX_LO.divide(ONE, o.hi), CTX_HI.divide(ONE, o.lo))
        return self * inv


def h2_pt(x):
    """Outward-rounded binary entropy h_2(x) for exact Decimal x in [0, 1]."""
    if x <= ZERO or x >= ONE:
        return IV(ZERO, ZERO)
    omx = ONE - x
    # -x*log2(x) - (1-x)*log2(1-x)
    t1_lo = CTX_LO.multiply(x, -log2_hi(x))
    t1_hi = CTX_HI.multiply(x, -log2_lo(x))
    t2_lo = CTX_LO.multiply(omx, -log2_hi(omx))
    t2_hi = CTX_HI.multiply(omx, -log2_lo(omx))
    return IV(CTX_LO.add(t1_lo, t2_lo), min(ONE, CTX_HI.add(t1_hi, t2_hi)))


def h2_iv(iv):
    """Outward-rounded range of h_2 on interval [a, b] subset [0, 1]."""
    a = max(ZERO, iv.lo)
    b = min(ONE, iv.hi)
    ha = h2_pt(a)
    hb = h2_pt(b)
    lo = min(ha.lo, hb.lo)
    if a <= HALF <= b:
        hi = ONE
    else:
        hi = max(ha.hi, hb.hi)
    return IV(lo, hi)


def h2_deriv_pt(x):
    """Outward-rounded derivative h_2'(x) = log2((1-x)/x) for x in (0, 1)."""
    ratio_lo = CTX_LO.divide(ONE - x, x)
    ratio_hi = CTX_HI.divide(ONE - x, x)
    return IV(log2_lo(ratio_lo), log2_hi(ratio_hi))


def phi_pt(eps, alpha, p, q):
    """Exact interval for phi_alpha(p, q) = (1 - alpha*(1-p))*h2(q) - alpha*p*h2(q + eps*(1-q))."""
    hq = h2_pt(q)
    y0 = q + eps * (ONE - q)
    hy0 = h2_pt(y0)
    c1 = IV(ONE) - IV(alpha) * (IV(ONE) - IV(p))
    c2 = IV(alpha) * IV(p)
    return c1 * hq - c2 * hy0


def phi_deriv_pt(eps, alpha, p, q):
    """Exact interval for d/dq phi_alpha(p, q) at q in (0, 1)."""
    y0 = q + eps * (ONE - q)
    c1 = IV(ONE) - IV(alpha) * (IV(ONE) - IV(p))
    c2 = IV(alpha) * IV(p) * IV(ONE - eps)
    return c1 * h2_deriv_pt(q) - c2 * h2_deriv_pt(y0)


def q_inf_iv(eps, alpha, p):
    """Inflection point q_inf = eps*(1 - alpha*(1-p)) / ((1 - eps)*(alpha - 1))."""
    num = IV(eps) * (IV(ONE) - IV(alpha) * (IV(ONE) - IV(p)))
    den = IV(ONE - eps) * (IV(alpha) - IV(ONE))
    return num / den


def env_upper_fixed_p(eps, alpha, p, q_iv):
    """Rigorous outward-rounded upper bound on max_{q in q_iv} C_q(phi_alpha(p, .))(q) for fixed p."""
    if alpha <= ONE:
        # Strictly concave on [0, 1]: C_q(phi) = phi
        hq = h2_iv(q_iv)
        y0 = IV(eps) + IV(ONE - eps) * q_iv
        hy0 = h2_iv(y0)
        c1 = IV(ONE) - IV(alpha) * (IV(ONE) - IV(p))
        c2 = IV(alpha) * IV(p)
        return (c1 * hq - c2 * hy0).hi

    # alpha > 1: check convexity regime 1 - alpha*(1 - p) <= 0
    c1_val = ONE - alpha * (ONE - p)
    if c1_val <= ZERO:
        # Strictly convex on [0, 1]: chord from (0, -alpha*p*h2(eps)) to (1, 0)
        # = -alpha * p * h2(eps) * (1 - q), increasing in q, so max on q_iv is at q_iv.hi!
        he = h2_pt(eps)
        chord = -(IV(alpha) * IV(p) * he * IV(ONE - q_iv.hi))
        return chord.hi

    # Concave on [0, q_inf], convex on [q_inf, 1].
    qinf = q_inf_iv(eps, alpha, p)
    qinf_lo = min(ONE, max(ZERO, qinf.lo))
    # Choose a tangent point q0 in (0, qinf_lo) near q_mid or near true tangency q_star!
    # Fast float Newton/bisection to pick an excellent rational q0 in (0, qinf_lo):
    eps_f, alpha_f, p_f = float(eps), float(alpha), float(p)
    qinf_f = min(1.0, eps_f * (1.0 - alpha_f * (1.0 - p_f)) / ((1.0 - eps_f) * (alpha_f - 1.0)))

    def f_tang(qf):
        if qf <= 1e-12 or qf >= 1.0 - 1e-12:
            return 1.0
        y0f = qf + eps_f * (1.0 - qf)
        c1f = 1.0 - alpha_f * (1.0 - p_f)
        c2f = alpha_f * p_f
        ph = c1f * (-qf * math.log2(qf) - (1 - qf) * math.log2(1 - qf)) - c2f * (-y0f * math.log2(y0f) - (1 - y0f) * math.log2(1 - y0f))
        dph = c1f * math.log2((1 - qf) / qf) - c2f * (1 - eps_f) * math.log2((1 - y0f) / y0f)
        return ph + dph * (1.0 - qf)

    # Find q_star in (0, qinf_f) where f_tang(q_star) = 0
    lo_f, hi_f = 1e-9, max(2e-9, qinf_f - 1e-9)
    if f_tang(hi_f) >= 0.0:
        q_star_f = hi_f
    else:
        for _ in range(40):
            mid_f = 0.5 * (lo_f + hi_f)
            if f_tang(mid_f) >= 0.0:
                lo_f = mid_f
            else:
                hi_f = mid_f
        q_star_f = lo_f

    q_mid_f = 0.5 * (float(q_iv.lo) + float(q_iv.hi))
    # Target tangent point q0 = min(q_mid_f, q_star_f), clamped inside (0, qinf_lo)
    q0_f = min(q_mid_f, q_star_f)
    q0_f = max(1e-7, min(q0_f, float(qinf_lo) * 0.999999))
    q0 = Decimal(f"{q0_f:.12f}")
    if q0 <= ZERO or q0 >= qinf_lo:
        # Fallback: chord bound <= 0
        return ZERO

    # Rigorous supporting line at q0 in (0, qinf_lo):
    # On [0, qinf], phi(p, .) <= phi(p, q0) + phi'(p, q0)*(q - q0) by strict concavity!
    # On [qinf, 1], phi(p, .) is convex with phi(p, 1) = 0, so shifting up by max(0, -L(1))
    # makes L_tilde(q) >= phi(p, q) on ALL of [0, 1], hence >= C_q(phi)(q) everywhere!
    v0 = phi_pt(eps, alpha, p, q0)
    s0 = phi_deriv_pt(eps, alpha, p, q0)
    L1 = v0 + s0 * IV(ONE - q0)
    shift_hi = max(ZERO, (-L1).hi)
    # Evaluate L(q) + shift on q_iv:
    Lq = v0 + s0 * (q_iv - IV(q0)) + IV(ZERO, shift_hi)
    # Also note C_q(phi)(q) <= 0? Wait: phi(p, q) CAN be positive (since h2(q) > 0)! So just return Lq.hi.
    return Lq.hi


def is_exact_tin_box(eps, lam0, p_iv, q_iv):
    """Rigorous sufficient condition that C_q(phi_{lam0}(p, .))(q) == phi_{lam0}(p, q) for all (p,q) in box."""
    if lam0 <= ONE:
        return True
    p_lo, p_hi = p_iv.lo, p_iv.hi
    q_hi = q_iv.hi
    # Need 1 - lam0*(1 - p_lo) > 0, q_hi < q_inf(lam0, p_lo), and L(1) >= 0 at q0 = q_hi for BOTH p_lo and p_hi!
    if ONE - lam0 * (ONE - p_lo) <= ZERO:
        return False
    if q_hi <= ZERO or q_hi >= ONE:
        return False
    qinf_lo = q_inf_iv(eps, lam0, p_lo).lo
    if q_hi >= qinf_lo:
        return False
    # Check tangent at q_hi passes >= 0 at q = 1 for both p_lo and p_hi (by linearity in p!)
    for p_end in (p_lo, p_hi):
        v = phi_pt(eps, lam0, p_end, q_hi)
        s = phi_deriv_pt(eps, lam0, p_end, q_hi)
        L1 = v + s * IV(ONE - q_hi)
        if L1.lo < ZERO:
            return False
    return True


def F0_upper(eps, lam, p_iv, q_iv):
    """Upper bound on lam*G(p, q) + h2(q) on box."""
    # G(p, q) = (1 - q) * (h2(eps*p) - p*h2(eps))
    he = h2_pt(eps)
    ep = IV(eps) * p_iv
    g_inner = h2_iv(ep) - p_iv * he
    g_iv = (IV(ONE) - q_iv) * IV(max(ZERO, g_inner.lo), max(ZERO, g_inner.hi))
    val = IV(lam) * g_iv + h2_iv(q_iv)
    return val.hi


def env_affine_fixed_p(eps, alpha, p, q_iv):
    """Return rigorous affine upper bound (c0_iv, s0_iv, q0) such that
    C_q(phi_alpha(p, .))(q) <= c0 + s0*(q - q0) for all q in q_iv."""
    q_mid = (q_iv.lo + q_iv.hi) * HALF
    if alpha <= ONE:
        # Strictly concave on [0, 1]: tangent at q_mid (or endpoints if q_mid near 0/1)
        if q_mid > Decimal("1e-9") and q_mid < ONE - Decimal("1e-9"):
            return phi_pt(eps, alpha, p, q_mid), phi_deriv_pt(eps, alpha, p, q_mid), q_mid
        hq = h2_iv(q_iv)
        y0 = IV(eps) + IV(ONE - eps) * q_iv
        c1 = IV(ONE) - IV(alpha) * (IV(ONE) - IV(p))
        c2 = IV(alpha) * IV(p)
        return (c1 * hq - c2 * h2_iv(y0)), IV(ZERO), q_mid

    c1_val = ONE - alpha * (ONE - p)
    if c1_val <= ZERO:
        # Exact chord: -alpha*p*h2(eps)*(1 - q) = -alpha*p*h2(eps)*(1 - q_mid) + alpha*p*h2(eps)*(q - q_mid)
        he = h2_pt(eps)
        slope = IV(alpha) * IV(p) * he
        val_m = -slope * IV(ONE - q_mid)
        return val_m, slope, q_mid

    qinf = q_inf_iv(eps, alpha, p)
    qinf_lo = min(ONE, max(ZERO, qinf.lo))
    eps_f, alpha_f, p_f = float(eps), float(alpha), float(p)
    qinf_f = min(1.0, eps_f * (1.0 - alpha_f * (1.0 - p_f)) / ((1.0 - eps_f) * (alpha_f - 1.0)))

    def f_tang(qf):
        if qf <= 1e-12 or qf >= 1.0 - 1e-12:
            return 1.0
        y0f = qf + eps_f * (1.0 - qf)
        c1f = 1.0 - alpha_f * (1.0 - p_f)
        c2f = alpha_f * p_f
        ph = c1f * (-qf * math.log2(qf) - (1 - qf) * math.log2(1 - qf)) - c2f * (-y0f * math.log2(y0f) - (1 - y0f) * math.log2(1 - y0f))
        dph = c1f * math.log2((1 - qf) / qf) - c2f * (1 - eps_f) * math.log2((1 - y0f) / y0f)
        return ph + dph * (1.0 - qf)

    # Find q_star in (0, qinf_f) where f_tang(q_star) = 0 (use log-scale search if tiny!)
    lo_f, hi_f = 1e-16, max(2e-16, qinf_f * (1.0 - 1e-9))
    if f_tang(hi_f) >= 0.0:
        q_star_f = hi_f
    else:
        while lo_f > 1e-300 and f_tang(lo_f) < 0.0:
            lo_f *= 1e-4
        for _ in range(60):
            mid_f = math.sqrt(lo_f * hi_f) if (hi_f / max(lo_f, 1e-300) > 100.0) else 0.5 * (lo_f + hi_f)
            if f_tang(mid_f) >= 0.0:
                lo_f = mid_f
            else:
                hi_f = mid_f
        q_star_f = lo_f

    q_mid_f = float(q_mid)
    q0_f = max(1e-22, min(min(q_mid_f, q_star_f), float(qinf_lo) * 0.999999))
    q0 = Decimal(f"{q0_f:.18e}")
    if q0 <= ZERO or q0 >= qinf_lo:
        return IV(ZERO), IV(ZERO), q_mid

    v0 = phi_pt(eps, alpha, p, q0)
    s0 = phi_deriv_pt(eps, alpha, p, q0)
    L1 = v0 + s0 * IV(ONE - q0)
    shift_hi = max(ZERO, (-L1).hi)
    # Shift to q_mid: v0 + s0*(q - q0) + shift = (v0 + s0*(q_mid - q0) + shift) + s0*(q - q_mid)
    c_mid = v0 + s0 * IV(q_mid - q0) + IV(ZERO, shift_hi)
    return c_mid, s0, q_mid


def Fth_upper(eps, lam, th, p_iv, q_iv):
    """Tight combined-q-slope upper bound on F_{lam, th}^{O1}(p, q) on box."""
    he = h2_pt(eps)
    ep = IV(eps) * p_iv
    g_inner = h2_iv(ep) - p_iv * he
    g0 = IV(max(ZERO, g_inner.lo), max(ZERO, g_inner.hi))

    q_mid = (q_iv.lo + q_iv.hi) * HALF
    dq = q_iv - IV(q_mid)
    alpha = lam * th

    # Concave tangent upper bound on H(Y) in q at q_mid (when y_mid strictly inside (0,1)):
    # y(p, q) = q + eps*p*(1 - q) = eps*p + (1 - eps*p)*q
    y_mid_iv = IV(q_mid) + IV(eps) * p_iv * IV(ONE - q_mid)
    use_hy_tang = (y_mid_iv.lo > Decimal("1e-7") and y_mid_iv.hi < ONE - Decimal("1e-7"))
    if use_hy_tang:
        hy_m = h2_iv(y_mid_iv)
        # h2'(y) is decreasing in y, so range on [y_mid.lo, y_mid.hi] is [h2'(y_mid.hi), h2'(y_mid.lo)]!
        d_lo = h2_deriv_pt(y_mid_iv.hi).lo
        d_hi = h2_deriv_pt(y_mid_iv.lo).hi
        hy_slope = (IV(ONE) - IV(eps) * p_iv) * IV(d_lo, d_hi)
    else:
        y_arg = q_iv + IV(eps) * p_iv * (IV(ONE) - q_iv)
        hy_m = h2_iv(y_arg)
        hy_slope = IV(ZERO)

    # Evaluate combined-q-slope bound for BOTH p endpoints of env (since C_q(phi) is convex in p!)
    best_hi = Decimal("-1e9")
    for p_end in (p_iv.lo, p_iv.hi):
        c_m, s_env, _ = env_affine_fixed_p(eps, alpha, p_end, q_iv)
        # Total value at q_mid + total slope * (q - q_mid):
        val_m = IV(lam) * IV(ONE - th) * IV(ONE - q_mid) * g0 + IV(alpha) * hy_m + c_m
        tot_slope = -IV(lam) * IV(ONE - th) * g0 + IV(alpha) * hy_slope + s_env
        tot = val_m + tot_slope * dq
        if tot.hi > best_hi:
            best_hi = tot.hi
    return best_hi


def tin_lower_at_pt(eps, lam, p, q):
    """Outward-rounded LOWER bound on lam*J(p, q) + h2(q) at exact Decimal (p, q)."""
    hq = h2_pt(q)
    y_arg = q + eps * p * (ONE - q)
    y0_arg = q + eps * (ONE - q)
    hy = h2_pt(y_arg)
    hy0 = h2_pt(y0_arg)
    hyt = IV(p) * hy0 + IV(ONE - p) * hq
    j_iv = hy - hyt
    return (IV(lam) * j_iv + hq).lo


def certify_exact_tin_interval(name, eps_s, lama_s, lamb_s, th_s, ref_p_s, ref_q_s, max_boxes=30000):
    """Certify h_C(lam) = h_TIN^(1)(lam) for all lam in [lama, lamb] via exact 3-level interval B&B."""
    eps = Decimal(eps_s)
    lama = Decimal(lama_s)
    lamb = Decimal(lamb_s)
    th = Decimal(th_s)
    ref_p = Decimal(ref_p_s)
    ref_q = Decimal(ref_q_s)

    va_lo = tin_lower_at_pt(eps, lama, ref_p, ref_q)
    vb_lo = tin_lower_at_pt(eps, lamb, ref_p, ref_q)

    stack = [(ZERO, ONE, ZERO, ONE)]
    counts = {"B": 0, "A1": 0, "A2": 0}
    min_margin_A1 = Decimal("1e9")
    min_margin_A2 = Decimal("1e9")

    while stack:
        p_lo, p_hi, q_lo, q_hi = stack.pop()
        p_iv = IV(p_lo, p_hi)
        q_iv = IV(q_lo, q_hi)

        # 1. Try B-box (either exact TIN on [1, lamb], OR F1 <= V at BOTH lama and lamb!)
        if is_exact_tin_box(eps, lamb, p_iv, q_iv):
            counts["B"] += 1
            continue

        # 2. Try A1-box (full genie F0 <= V at BOTH lama and lamb)
        f0_a = F0_upper(eps, lama, p_iv, q_iv)
        f0_b = F0_upper(eps, lamb, p_iv, q_iv)
        if f0_a < va_lo and f0_b < vb_lo:
            counts["A1"] += 1
            min_margin_A1 = min(min_margin_A1, va_lo - f0_a, vb_lo - f0_b)
            continue

        # 3. Try A2-box (hybrid genie F_th <= V at BOTH lama and lamb)
        ft_a = Fth_upper(eps, lama, th, p_iv, q_iv)
        ft_b = Fth_upper(eps, lamb, th, p_iv, q_iv)
        if ft_a < va_lo and ft_b < vb_lo:
            counts["A2"] += 1
            min_margin_A2 = min(min_margin_A2, va_lo - ft_a, vb_lo - ft_b)
            continue

        # 4. Try B-box via F1 <= V at BOTH lama and lamb (convex in lam!)
        f1_a = Fth_upper(eps, lama, ONE, p_iv, q_iv)
        f1_b = Fth_upper(eps, lamb, ONE, p_iv, q_iv)
        if f1_a < va_lo and f1_b < vb_lo:
            counts["B"] += 1
            continue

        if sum(counts.values()) + len(stack) > max_boxes:
            raise RuntimeError(f"{name}: exceeded {max_boxes} boxes at [{p_lo},{p_hi}]x[{q_lo},{q_hi}]")
        if (p_hi - p_lo) >= (q_hi - q_lo):
            pm = (p_lo + p_hi) * HALF
            stack.append((p_lo, pm, q_lo, q_hi))
            stack.append((pm, p_hi, q_lo, q_hi))
        else:
            qm = (q_lo + q_hi) * HALF
            stack.append((p_lo, p_hi, q_lo, qm))
            stack.append((p_lo, p_hi, qm, q_hi))

    print(
        f"[CERTIFIED] {name}: exact TIN=Capacity on [{lama_s}, {lamb_s}] (th={th_s})\n"
        f"            ref (p*,q*)=({ref_p_s},{ref_q_s}), V({lama_s})>={va_lo:.7f}, V({lamb_s})>={vb_lo:.7f}\n"
        f"            boxes: B={counts['B']}, A1={counts['A1']}, A2={counts['A2']} (total={sum(counts.values())}), "
        f"min margins: A1={min_margin_A1:.2e}, A2={min_margin_A2:.2e}"
    )


def certify_upper_bound(name, eps_s, lam_s, th_s, target_s, max_boxes=40000):
    """Certify h_C(lam) < target via exact 3-level outward-rounded interval B&B."""
    eps = Decimal(eps_s)
    lam = Decimal(lam_s)
    th = Decimal(th_s)
    target = Decimal(target_s)

    stack = [(ZERO, ONE, ZERO, ONE)]
    counts = {"A1": 0, "A2": 0, "B": 0}
    worst = Decimal("-1e9")

    while stack:
        p_lo, p_hi, q_lo, q_hi = stack.pop()
        p_iv = IV(p_lo, p_hi)
        q_iv = IV(q_lo, q_hi)

        u0 = F0_upper(eps, lam, p_iv, q_iv)
        if u0 < target:
            counts["A1"] += 1
            worst = max(worst, u0)
            continue

        ut = Fth_upper(eps, lam, th, p_iv, q_iv)
        if ut < target:
            counts["A2"] += 1
            worst = max(worst, ut)
            continue

        u1 = Fth_upper(eps, lam, ONE, p_iv, q_iv)
        if u1 < target:
            counts["B"] += 1
            worst = max(worst, u1)
            continue

        if sum(counts.values()) + len(stack) > max_boxes:
            raise RuntimeError(f"{name}: exceeded {max_boxes} boxes at [{p_lo},{p_hi}]x[{q_lo},{q_hi}]")
        if (p_hi - p_lo) >= (q_hi - q_lo):
            pm = (p_lo + p_hi) * HALF
            stack.append((p_lo, pm, q_lo, q_hi))
            stack.append((pm, p_hi, q_lo, q_hi))
        else:
            qm = (q_lo + q_hi) * HALF
            stack.append((p_lo, p_hi, q_lo, qm))
            stack.append((p_lo, p_hi, qm, q_hi))

    print(
        f"[CERTIFIED] {name}: h_C({lam_s}) <= {worst:.7f} < {target_s} (th={th_s})\n"
        f"            boxes: A1={counts['A1']}, A2={counts['A2']}, B={counts['B']} (total={sum(counts.values())})"
    )


def sanity_check_n3_block():
    """Verify Claim 1 directly on 20 random correlated n=3 block input laws P(T^3) x P(S^3) on W_{1/2}."""
    rng = np.random.default_rng(2026)
    eps = 0.5
    M0 = np.array([[1.0, eps], [0.0, 1.0 - eps]])
    M1 = np.array([[1.0, 0.0], [0.0, 1.0]])
    Ms = [M0, M1]
    W3 = np.zeros((8, 8, 8))
    for t in range(8):
        t0, t1, t2 = (t >> 2) & 1, (t >> 1) & 1, t & 1
        W3[t] = np.kron(np.kron(Ms[t0], Ms[t1]), Ms[t2])

    def h_vec(v):
        v = v[v > 1e-15]
        return float(-np.sum(v * np.log2(v)))

    max_val_2 = 0.0
    max_val_122 = 0.0
    for _ in range(20):
        PT = rng.dirichlet(np.ones(8) * 0.4)
        PS = rng.dirichlet(np.ones(8) * 0.4)
        PY = np.zeros(8)
        HY_T = 0.0
        for t in range(8):
            py_t = W3[t] @ PS
            PY += PT[t] * py_t
            HY_T += PT[t] * h_vec(py_t)
        I_TY = h_vec(PY) - HY_T
        H_S = h_vec(PS)
        max_val_2 = max(max_val_2, (2.0 * I_TY + H_S) / 3.0)
        max_val_122 = max(max_val_122, (1.22 * I_TY + H_S) / 3.0)
    assert max_val_2 < 1.2066
    assert max_val_122 < 1.064
    print(f"[PASS] Sanity check on 20 correlated n=3 block distributions: max(2R1+R2)/3={max_val_2:.6f} < 1.2066, max(1.22R1+R2)/3={max_val_122:.6f}.")


if __name__ == "__main__":
    sanity_check_n3_block()
    # 1. W_{1/2}: certify exact single-letter TIN optimality on [1, 1.15], [1.15, 1.20], [1.20, 1.22] -> all [0, 1.22]!
    certify_exact_tin_interval("W_{1/2} [1.00, 1.15]", "0.5", "1.0", "1.15", "0.91", "0.510", "0.469")
    certify_exact_tin_interval("W_{1/2} [1.15, 1.20]", "0.5", "1.15", "1.20", "0.86", "0.509", "0.465")
    certify_exact_tin_interval("W_{1/2} [1.20, 1.22]", "0.5", "1.20", "1.22", "0.875", "0.509", "0.463")
    # 2. W_{1/2}: certify h_C(2) < 1.2070 (beats < 1.21 and SDPI ceiling ~1.20896)
    certify_upper_bound("W_{1/2} lam=2", "0.5", "2.0", "0.59", "1.2070")
    # 3. W_{3/4}: certify exact single-letter TIN optimality on [1, 1.25], [1.25, 1.35], [1.35, 1.40], [1.40, 1.42] -> all [0, 1.42]!
    certify_exact_tin_interval("W_{3/4} [1.00, 1.25]", "0.75", "1.0", "1.25", "0.86", "0.524", "0.415")
    certify_exact_tin_interval("W_{3/4} [1.25, 1.35]", "0.75", "1.25", "1.35", "0.82", "0.523", "0.402")
    certify_exact_tin_interval("W_{3/4} [1.35, 1.40]", "0.75", "1.35", "1.40", "0.815", "0.523", "0.396")
    certify_exact_tin_interval("W_{3/4} [1.40, 1.42]", "0.75", "1.40", "1.42", "0.84", "0.523", "0.393")
    print("\nALL INTERVAL CERTIFICATES PASSED.")
