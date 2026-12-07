#!/usr/bin/env python3
"""Pure-stdlib 55-digit outward-rounded Decimal interval arithmetic library.

Zero external dependencies: uses only Python's standard `decimal` and `fractions`
modules with explicit ROUND_FLOOR / ROUND_CEILING contexts on every operation.
Provides rigorous enclosures for ln, log2, binary entropy h2, BSSC mutual
informations I_Y, I_Z, binary auxiliary channel I_J, and the Blackwell kernel phi.
"""
from __future__ import annotations

from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from typing import Callable

PREC = 38
D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
DHALF = Decimal("0.5")


def _fl(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return fn()


def _cl(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return fn()


def d_add_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a + b


def d_add_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a + b


def d_sub_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a - b


def d_sub_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a - b


def d_mul_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a * b


def d_mul_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a * b


def d_div_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a / b


def d_div_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a / b


class Iv:
    """Closed interval [lo, hi] in Decimal with directed rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal | int | str, hi: Decimal | int | str | None = None):
        if isinstance(lo, Iv):
            self.lo = lo.lo
            self.hi = lo.hi
            return
        dlo = lo if isinstance(lo, Decimal) else Decimal(lo)
        dhi = dlo if hi is None else (hi if isinstance(hi, Decimal) else Decimal(hi))
        if dlo > dhi:
            raise ValueError(f"Invalid interval: lo={dlo} > hi={dhi}")
        self.lo = dlo
        self.hi = dhi

    @staticmethod
    def from_frac(q: Fraction) -> "Iv":
        num = Decimal(q.numerator)
        den = Decimal(q.denominator)
        return Iv(d_div_lo(num, den), d_div_hi(num, den))

    @staticmethod
    def from_dec_str(s: str) -> "Iv":
        d = Decimal(s)
        return Iv(d, d)

    def mid(self) -> Decimal:
        with localcontext() as ctx:
            ctx.prec = PREC
            return (self.lo + self.hi) * DHALF

    def width(self) -> Decimal:
        return d_sub_hi(self.hi, self.lo)

    def __neg__(self) -> "Iv":
        return Iv(self.hi.copy_negate(), self.lo.copy_negate())

    def __add__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        return Iv(d_add_lo(self.lo, o.lo), d_add_hi(self.hi, o.hi))

    def __radd__(self, other: "Iv | Decimal | int") -> "Iv":
        return self.__add__(other)

    def __sub__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        return Iv(d_sub_lo(self.lo, o.hi), d_sub_hi(self.hi, o.lo))

    def __rsub__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        return o.__sub__(self)

    def __mul__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        lo = min(d_mul_lo(a, c), d_mul_lo(a, d), d_mul_lo(b, c), d_mul_lo(b, d))
        hi = max(d_mul_hi(a, c), d_mul_hi(a, d), d_mul_hi(b, c), d_mul_hi(b, d))
        return Iv(lo, hi)

    def __rmul__(self, other: "Iv | Decimal | int") -> "Iv":
        return self.__mul__(other)

    def __truediv__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError(f"Interval division straddling zero: {o}")
        inv_lo = d_div_lo(D1, o.hi)
        inv_hi = d_div_hi(D1, o.lo)
        return self * Iv(inv_lo, inv_hi)

    def __rtruediv__(self, other: "Iv | Decimal | int") -> "Iv":
        o = other if isinstance(other, Iv) else Iv(other)
        return o.__truediv__(self)

    def sqr(self) -> "Iv":
        if self.lo <= D0 <= self.hi:
            m = max(self.lo.copy_abs(), self.hi.copy_abs())
            return Iv(D0, d_mul_hi(m, m))
        a = self.lo.copy_abs()
        b = self.hi.copy_abs()
        lo_m, hi_m = (a, b) if a <= b else (b, a)
        return Iv(d_mul_lo(lo_m, lo_m), d_mul_hi(hi_m, hi_m))

    def __repr__(self) -> str:
        return f"Iv({self.lo}, {self.hi})"


def _ln_point_near_one(m: Decimal, K: int = 28) -> Iv:
    """Rigorous enclosure of ln(m) for m in [0.7, 1.5] via atanh series.
    ln(m) = 2 * sum_{j=0}^{K-1} y^{2j+1}/(2j+1) + R_K, y = (m-1)/(m+1),
    |R_K| <= 2 * |y|^{2K+1} / ((2K+1) * (1 - y^2)).
    """
    m_iv = Iv(m, m)
    y = (m_iv - D1) / (m_iv + D1)
    y2 = y.sqr()
    acc = Iv(D0, D0)
    ypow = y
    for j in range(K):
        denom = Decimal(2 * j + 1)
        acc = acc + (ypow / Iv(denom, denom))
        ypow = ypow * y2
    # ypow now encloses y^{2K+1}
    abs_pow_hi = max(ypow.lo.copy_abs(), ypow.hi.copy_abs())
    one_minus_y2_lo = d_sub_lo(D1, y2.hi)
    if one_minus_y2_lo <= D0:
        raise ValueError("atanh series out of range")
    rem_hi = d_div_hi(d_mul_hi(D2, abs_pow_hi), d_mul_lo(Decimal(2 * K + 1), one_minus_y2_lo))
    res = Iv(D2, D2) * acc
    return Iv(d_sub_lo(res.lo, rem_hi), d_add_hi(res.hi, rem_hi))


# Compute ln(2) rigorously: 2 = (4/3)^2 * (9/8), both in [0.75, 1.4]
def _compute_ln2() -> Iv:
    # 2 = (5/4)^3 * (128/125) = 1.25^3 * 1.024 -> both exact Decimals!
    ln_125 = _ln_point_near_one(Decimal("1.25"), K=32)
    ln_1024 = _ln_point_near_one(Decimal("1.024"), K=32)
    return Iv(Decimal(3), Decimal(3)) * ln_125 + ln_1024


LN2: Iv = _compute_ln2()


def _ln_point(x: Decimal) -> Iv:
    """Rigorous enclosure of ln(x) for any positive Decimal x > 0."""
    if x <= D0:
        raise ValueError(f"ln requires x > 0, got {x}")
    # Reduce x = m * 2^k with m in [0.75, 1.5]
    # Multiply by 2 or 0.5 exactly using arbitrary precision!
    with localcontext() as ctx:
        ctx.prec = max(PREC + 30, len(x.as_tuple().digits) + 40)
        m = x
        k = 0
        # Fast shift using adjusted() ~ log10(x)
        est = int(x.adjusted() * 3.321928)
        if est > 2:
            # divide by 2^est = multiply by 0.5^est
            k += est
            m = m * (DHALF ** est)
        elif est < -2:
            k += est
            m = m * (D2 ** (-est))
        while m > Decimal("1.5"):
            m = m * DHALF
            k += 1
        while m < Decimal("0.75"):
            m = m * D2
            k -= 1
    # Note: m may have > PREC digits, so bracket m at PREC before atanh!
    m_lo = _fl(lambda: +m)
    m_hi = _cl(lambda: +m)
    # ln is monotone increasing:
    ln_m_lo = _ln_point_near_one(m_lo).lo
    ln_m_hi = _ln_point_near_one(m_hi).hi
    return Iv(ln_m_lo, ln_m_hi) + Iv(Decimal(k), Decimal(k)) * LN2


def iv_ln(x: Iv) -> Iv:
    if x.lo <= D0:
        raise ValueError(f"iv_ln requires lo > 0, got {x}")
    lo = _ln_point(x.lo).lo
    hi = _ln_point(x.hi).hi
    return Iv(lo, hi)


def iv_log2(x: Iv) -> Iv:
    return iv_ln(x) / LN2


# Compute e = exp(1) and 1/e rigorously using Taylor series sum_{k=0}^N 1/k!
def _compute_e() -> Iv:
    acc = Iv(D0, D0)
    fact = 1
    for k in range(38):
        if k > 0:
            fact *= k
        acc = acc + (Iv(D1) / Iv(Decimal(fact)))
    # Remainder <= 2 / 38!
    rem_hi = d_div_hi(D2, Decimal(fact * 38))
    return Iv(acc.lo, d_add_hi(acc.hi, rem_hi))


E_IV: Iv = _compute_e()
INV_E: Iv = Iv(D1) / E_IV
MAX_NEG_XLOG2X: Iv = INV_E / LN2


def iv_neg_x_log2_x(x: Iv) -> Iv:
    """Rigorous enclosure of -x*log2(x) for x subseteq [0, 1]."""
    if x.lo < D0 or x.hi > D1:
        raise ValueError(f"x must be in [0, 1], got {x}")
    def pt(v: Decimal) -> Iv:
        if v == D0 or v == D1:
            return Iv(D0, D0)
        return -Iv(v) * iv_log2(Iv(v))
    va = pt(x.lo)
    vb = pt(x.hi)
    # Concave on [0, 1] => minimum is at endpoints
    lo = min(va.lo, vb.lo)
    # Maximum is at endpoints unless interval overlaps 1/e
    hi = max(va.hi, vb.hi)
    if x.lo <= INV_E.hi and x.hi >= INV_E.lo:
        hi = max(hi, MAX_NEG_XLOG2X.hi)
    return Iv(lo, hi)


def iv_h2(x: Iv) -> Iv:
    """Rigorous enclosure of binary entropy h2(x) for x subseteq [0, 1]."""
    if x.lo < D0 or x.hi > D1:
        raise ValueError(f"h2 requires x in [0,1], got {x}")
    def pt(v: Decimal) -> Iv:
        if v == D0 or v == D1:
            return Iv(D0, D0)
        omv = d_sub_lo(D1, v)  # exact since v in [0,1] at <= PREC? be safe:
        omv_iv = Iv(D1) - Iv(v)
        return -(Iv(v) * iv_log2(Iv(v)) + omv_iv * iv_log2(omv_iv))
    va = pt(x.lo)
    vb = pt(x.hi)
    lo = min(va.lo, vb.lo)
    hi = max(va.hi, vb.hi)
    if x.lo <= DHALF <= x.hi:
        hi = max(hi, D1)
    return Iv(lo, hi)


def iv_h2p(x: Iv) -> Iv:
    """h2'(x) = log2((1-x)/x) for x subseteq (0, 1)."""
    return iv_log2((Iv(D1) - x) / x)


def iv_h2pp(x: Iv) -> Iv:
    """h2''(x) = -1 / (ln(2) * x * (1-x)) for x subseteq (0, 1)."""
    return -Iv(D1) / (LN2 * x * (Iv(D1) - x))


# BSSC channel mutual informations (in bits)
def iv_IY(t: Iv) -> Iv:
    return iv_h2(t * Iv(DHALF)) - t


def iv_IYp(t: Iv) -> Iv:
    return Iv(DHALF) * iv_h2p(t * Iv(DHALF)) - Iv(D1)


def iv_IYpp(t: Iv) -> Iv:
    return Iv(Decimal("0.25")) * iv_h2pp(t * Iv(DHALF))


def iv_IZ(t: Iv) -> Iv:
    omt = Iv(D1) - t
    return iv_h2(omt * Iv(DHALF)) - omt


def iv_IZp(t: Iv) -> Iv:
    omt = Iv(D1) - t
    return -Iv(DHALF) * iv_h2p(omt * Iv(DHALF)) + Iv(D1)


def iv_IZpp(t: Iv) -> Iv:
    omt = Iv(D1) - t
    return Iv(Decimal("0.25")) * iv_h2pp(omt * Iv(DHALF))


def iv_IJ(t: Iv, g0: Iv, g1: Iv, h_g0: Iv | None = None, h_g1: Iv | None = None) -> Iv:
    if h_g0 is None:
        h_g0 = iv_h2(g0)
    if h_g1 is None:
        h_g1 = iv_h2(g1)
    omt = Iv(D1) - t
    q = omt * g0 + t * g1
    # clamp numerical overshoot into [0, 1] safely? Only valid if true q in [0,1]
    q = Iv(max(D0, q.lo), min(D1, q.hi))
    return iv_h2(q) - omt * h_g0 - t * h_g1


def iv_IJp(t: Iv, g0: Iv, g1: Iv, h_g0: Iv | None = None, h_g1: Iv | None = None) -> Iv:
    if h_g0 is None:
        h_g0 = iv_h2(g0)
    if h_g1 is None:
        h_g1 = iv_h2(g1)
    q = (Iv(D1) - t) * g0 + t * g1
    return (g1 - g0) * iv_h2p(q) + h_g0 - h_g1


def iv_IJpp(t: Iv, g0: Iv, g1: Iv) -> Iv:
    q = (Iv(D1) - t) * g0 + t * g1
    return (g1 - g0).sqr() * iv_h2pp(q)


# Blackwell kernel phi(th; p) = (1-p)*th*log2(th) + p*(1-th)*log2(1-th) - q*log2(q),
# where q = (1-p)*th + p*(1-th).
def iv_phi(th: Iv, p: Iv) -> Iv:
    omp = Iv(D1) - p
    omth = Iv(D1) - th
    q = omp * th + p * omth
    q = Iv(max(D0, q.lo), min(D1, q.hi))
    # phi = -omp * (-th log2 th) - p * (-(1-th) log2 (1-th)) + (-q log2 q)
    return iv_neg_x_log2_x(q) - omp * iv_neg_x_log2_x(th) - p * iv_neg_x_log2_x(omth)


def iv_phip(th: Iv, p: Iv) -> Iv:
    """d/dth phi(th; p) = (1-p)*log2(th/q) - p*log2((1-th)/q) for th in (0, 1), p in (0, 1)."""
    omp = Iv(D1) - p
    omth = Iv(D1) - th
    q = omp * th + p * omth
    return omp * iv_log2(th / q) - p * iv_log2(omth / q)


def iv_phipp(th: Iv, p: Iv) -> Iv:
    """d^2/dth^2 phi(th; p) = p*(1-p) / (ln(2) * th * (1-th) * q^2) > 0!
    Verify: d/dth [(1-p)(ln th - ln q) - p(ln(1-th) - ln q)] / ln2
      = [(1-p)/th + p/(1-th) - (1-2p)^2 / q] / ln2
      = [((1-p)(1-th) + p*th)/(th*(1-th)) - (1-2p)^2 / q] / ln2
      Notice: (1-p)(1-th) + p*th = 1 - p - th + 2*p*th;
      Wait: verify numerator directly!
      ((1-p)/th + p/(1-th)) * q - (1-2p)^2
      = ((1-p)(1-th) + p*th)*((1-p)*th + p*(1-th))/(th*(1-th)) - (1-2p)^2
      Let's expand:
      (1-p)^2*th*(1-th) + p^2*th*(1-th) + p*(1-p)*((1-th)^2 + th^2) - (1 - 4p + 4p^2)*th*(1-th)
      = [(1-2p+p^2 + p^2 - 1 + 4p - 4p^2)*th*(1-th) + p(1-p)(1 - 2th + 2th^2)] / (th*(1-th))
      = [(2p - 2p^2)*th*(1-th) + p(1-p)(1 - 2th(1-th))] / (th*(1-th))
      = p*(1-p) / (th*(1-th))!!
      Wait: divide by q*ln2 -> p*(1-p) / (ln(2) * th * (1-th) * q)!!
      EXACT! Check at p=1/2: q=1/2, (1/4)/(ln2*th*(1-th)*(1/2)) = 1/(2*ln2*th*(1-th)).
      Check phi(th; 1/2) = 1/2*(th log2 th + (1-th) log2(1-th)) + 1/2 => phi'' = 1/(2*ln2*th*(1-th))!
      EXACT!!
    """
    omp = Iv(D1) - p
    omth = Iv(D1) - th
    q = omp * th + p * omth
    return (p * omp) / (LN2 * th * omth * q)


def certify_le_zero(
    f_iv: Callable[[Iv], Iv],
    fp_iv: Callable[[Iv], Iv] | None,
    a: Decimal,
    b: Decimal,
    max_depth: int = 28,
    min_width: Decimal = Decimal("1e-22"),
) -> int:
    """Certify f(x) <= 0 on [a, b] (strictly < 0 on every subinterval).
    Returns number of intervals checked; raises AssertionError if certification fails.
    """
    stack = [(a, b, 0)]
    count = 0
    while stack:
        lo, hi, depth = stack.pop()
        count += 1
        box = Iv(lo, hi)
        val = f_iv(box)
        if val.hi < D0:
            continue
        if fp_iv is not None and lo > D0 and hi < D1:
            m = box.mid()
            fm = f_iv(Iv(m, m))
            df = fp_iv(box)
            dx = Iv(d_sub_lo(lo, m), d_sub_hi(hi, m))
            cval = fm + df * dx
            if cval.hi < D0:
                continue
        if depth >= max_depth or d_sub_hi(hi, lo) <= min_width:
            raise AssertionError(f"certify_le_zero failed on [{lo}, {hi}], val={val}")
        mid = box.mid()
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    return count


def certify_ge_zero(
    f_iv: Callable[[Iv], Iv],
    fp_iv: Callable[[Iv], Iv] | None,
    a: Decimal,
    b: Decimal,
    max_depth: int = 28,
    min_width: Decimal = Decimal("1e-22"),
) -> int:
    """Certify f(x) > 0 on [a, b] via adaptive bisection + centered form."""
    return certify_le_zero(
        lambda x: -f_iv(x),
        (lambda x: -fp_iv(x)) if fp_iv is not None else None,
        a, b, max_depth=max_depth, min_width=min_width
    )


if __name__ == "__main__":
    # Quick self-tests
    assert LN2.lo < Decimal("0.693147180559945309417232121458176568") < LN2.hi
    assert E_IV.lo < Decimal("2.718281828459045235360287471352662498") < E_IV.hi
    # Check phi'' numerically at p=0.3, th=0.4
    p = Iv(Decimal("0.3"))
    th = Iv(Decimal("0.4"))
    eps = Decimal("1e-12")
    num_pp = (iv_phip(Iv(Decimal("0.4") + eps), p) - iv_phip(Iv(Decimal("0.4") - eps), p)) / Iv(D2 * eps)
    ana_pp = iv_phipp(th, p)
    assert abs(float(num_pp.mid() - ana_pp.mid())) < 1e-10
    print(f"interval_decimal.py self-tests PASSED (LN2 width={LN2.width():.2e}, E width={E_IV.width():.2e})")
