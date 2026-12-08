"""Exact-arithmetic checks for the sharp two-bit bound.

Verify the scalar bounds used in the analytic proof, then cover the
remaining two-parameter region by outward-rounded rational intervals.
No floating-point arithmetic or third-party package is used.
"""

from fractions import Fraction as Q
from functools import lru_cache

UNIT = 1 << 48
TERMS = 16
HALF = Q(1, 2)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -interval(other)

    def __rsub__(self, other):
        return interval(other) + -self

    def __mul__(self, other):
        other = interval(other)
        products = (
            self.lo * other.lo, self.lo * other.hi,
            self.hi * other.lo, self.hi * other.hi,
        )
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0 or other.hi < 0
        return self * Interval(1 / other.hi, 1 / other.lo)


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def rounded(lo, hi):
    return Interval(Q((lo * UNIT).__floor__(), UNIT),
                    Q((hi * UNIT).__ceil__(), UNIT))


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def ln_unit(x):
    """Enclose ln(x) for 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = z.numerator * UNIT // z.denominator
    hi = ceil_div(z.numerator * UNIT, z.denominator)
    square_lo = lo * lo // UNIT
    square_hi = ceil_div(hi * hi, UNIT)
    sum_lo = sum_hi = 0
    for j in range(TERMS):
        sum_lo += lo // (2 * j + 1)
        sum_hi += ceil_div(hi, 2 * j + 1)
        lo = lo * square_lo // UNIT
        hi = ceil_div(hi * square_hi, UNIT)
    # z <= 1/3, so 2/(1-z^2) <= 9/4 in the geometric tail.
    tail_hi = ceil_div(9 * hi, 4 * (2 * TERMS + 1))
    return Interval(Q(2 * sum_lo, UNIT), Q(2 * sum_hi + tail_hi, UNIT))


LN2 = ln_unit(Q(2))


def ln(x):
    assert x > 0
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    mantissa = x / Q(2)**exponent
    if mantissa < 1:
        mantissa *= 2
        exponent -= 1
    return ln_unit(mantissa) + exponent * LN2


@lru_cache(maxsize=200_000)
def h_point(p):
    assert 0 <= p <= 1
    if p in (0, 1):
        return Interval(0)
    if p == HALF:
        return Interval(1)
    value = (-p * ln(p) - (1 - p) * ln(1 - p)) / LN2
    return rounded(value.lo, value.hi)


def entropy(p):
    assert 0 <= p.lo <= p.hi <= HALF
    return Interval(h_point(p.lo).lo, h_point(p.hi).hi)


def xor(p, q):
    assert 0 <= p.lo <= p.hi <= HALF and 0 <= q.lo <= q.hi <= HALF
    return Interval(p.lo + q.lo - 2 * p.lo * q.lo,
                    p.hi + q.hi - 2 * p.hi * q.hi)


def h_prime(p):
    return Interval((ln((1 - p.hi) / p.hi) / LN2).lo,
                    (ln((1 - p.lo) / p.lo) / LN2).hi)


def h_second(p):
    return Interval(-1) / (p * (1 - p) * LN2)


def curvature_checks():
    bias = Interval(Q(11, 100), Q(1101, 10000))
    assert entropy(Interval(bias.lo)).hi < HALF < entropy(Interval(bias.hi)).lo
    bias = Interval(Q(1100278644, 10**10), Q(1100278645, 10**10))
    assert entropy(Interval(bias.lo)).hi < HALF < entropy(Interval(bias.hi)).lo
    k = 2 * (entropy(xor(bias, bias)) - HALF)
    assert k.lo > Q(2, 5)
    gp = (2 - 4 * bias) * h_prime(xor(bias, bias)) / h_prime(bias) - 1
    assert max(abs(gp.lo), abs(gp.hi)) < k.lo

    # The small-strip proof uses the entropy band [49/100, 51/100].
    assert h_point(Q(1, 10)).hi < Q(49, 100)
    assert h_point(Q(3, 25)).lo > Q(51, 100)
    for i in range(100, 120):
        p = Interval(Q(i, 1000), Q(i + 1, 1000))
        w = xor(p, p)
        wp = 2 - 4 * p
        slope = h_prime(w) * wp / h_prime(p)
        gpp = (h_second(w) * wp * wp - 4 * h_prime(w)
               - slope * h_second(p)) / (h_prime(p) * h_prime(p))
        assert gpp.lo > -3

    assert LN2.lo > Q(69, 100)
    assert Q(69, 100) * Q(7, 100) * Q(93, 100) > Q(1, 24)
    # The lower bound on Mrs. Gerber curvature uses squared bias in [1/2, 16/25].
    assert Q(19, 25)**2 > HALF and Q(4, 5)**2 == Q(16, 25)
    assert Q(2, 3) * LN2.lo * Q(16, 25) * Q(9, 25) > Q(2, 25)
    assert Q(3, 2) * 12**2 * Q(4, 25) / Q(21, 25) * Q(1, 25)**2 < Q(4, 25)

    s = Q(21, 25)
    assert s * h_point((1 - s) / s).lo > HALF
    assert s * h_point((1 - s) / (2 * s)).lo + (1 - s) > HALF
    return k


def verify_corner(k):
    pending = [(Interval(Q(11, 100), Q(4, 25)), Interval(0, HALF), 0)]
    checked = [0, 0, 0]
    deepest = 0
    while pending:
        u, r, depth = pending.pop()
        deepest = max(depth, deepest)
        assert depth <= 36, (u.lo, u.hi, r.lo, r.hi)
        s = 1 - u
        a = entropy(u)
        if a.hi < HALF:
            checked[0] += 1
            continue
        if max(abs(r.lo - u.hi), abs(r.hi - u.lo)) <= Q(1, 25):
            checked[1] += 1
            continue

        # q increases in u and decreases in r.
        q = Interval(u.lo * (1 - r.hi) / (1 - u.lo),
                     u.hi * (1 - r.lo) / (1 - u.hi))
        b = s * entropy(q) + u * entropy(r)
        if b.lo > HALF:
            checked[0] += 1
            continue
        total = a + b
        target = k.hi * min(total.hi, 2 - total.lo, 1)
        gap = (entropy(xor(u, u)) + s * s * entropy(xor(q, q))
               + 2 * s * u * entropy(xor(q, r))
               + u * u * entropy(xor(r, r)) - total)
        if gap.lo > target:
            checked[2] += 1
            continue

        split_u = u.hi - u.lo >= r.hi - r.lo
        side = u if split_u else r
        mid = (side.lo + side.hi) / 2
        for part in (Interval(side.lo, mid), Interval(mid, side.hi)):
            pending.append((part, r, depth + 1) if split_u else
                           (u, part, depth + 1))
    print(f"Cover leaves: {checked[0]} outside, {checked[1]} analytic strip, "
          f"{checked[2]} strictly positive. Maximum depth: {deepest}.")


if __name__ == "__main__":
    verify_corner(curvature_checks())
