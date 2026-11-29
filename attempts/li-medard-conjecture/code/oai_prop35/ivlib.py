"""Rigorous outward-rounded interval arithmetic on numpy float64 arrays.

Written for an independent re-check of Prop. 3.5 of OpenAI, "Hellinger contraction with
arbitrary Boolean output bias" (24 Sep 2026). It shares no code with the OpenAI
verification sources.

Soundness model.  IEEE-754 binary64 addition, subtraction, multiplication, division and
square root are correctly rounded (round to nearest).  numpy uses the hardware
instructions for these on float64.  Hence, for each elementary operation, the exact real
result r of the operation on the (exactly represented) endpoint values satisfies
nextafter(fl(r), -inf) <= r <= nextafter(fl(r), +inf).  Every operation below widens its
result by one ulp in each direction in this way, so every computed interval encloses the
exact range of the operation on its input intervals.  NaN propagates through
np.minimum/np.maximum and makes every positivity test false, so an undefined operation
can never certify anything.  `selftest()` checks the hardware assumptions used (no
flush-to-zero, correct rounding of a few known cases, nextafter monotonicity).

Three layers:
  Iv  -- an interval [lo, hi] of float64 arrays (or scalars for constants);
  AD  -- an interval value plus interval enclosures of the partial derivatives with
         respect to up to three box coordinates (forward mode);
  DD  -- divided-difference tuples on three nodes x0, x1, x2: entries for the values
         f(x0), f(x1), f(x2), the first differences f[x0,x1], f[x0,x2], f[x1,x2] and the
         second difference f[x0,x1,x2].  Products, reciprocals and square roots follow the
         Leibniz rule (equivalently: f evaluated at the upper bidiagonal matrix with the
         nodes on the diagonal, Opitz's formula), which never divides by a node distance
         and remains valid at repeated nodes.
"""
from fractions import Fraction

import numpy as np

_NI, _PI = -np.inf, np.inf


def _dn(x):
    return np.nextafter(x, _NI)


def _up(x):
    return np.nextafter(x, _PI)


def enclose(fr):
    """Floats lo <= fr <= hi for a Fraction (or int)."""
    fr = Fraction(fr)
    x = float(fr)
    if Fraction(x) == fr:
        return x, x
    if Fraction(x) < fr:
        return x, float(_up(x))
    return float(_dn(x)), x


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi

    @staticmethod
    def const(fr):
        lo, hi = enclose(fr)
        return Iv(np.float64(lo), np.float64(hi))

    def __add__(a, b):
        return Iv(_dn(a.lo + b.lo), _up(a.hi + b.hi))

    def __sub__(a, b):
        return Iv(_dn(a.lo - b.hi), _up(a.hi - b.lo))

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __mul__(a, b):
        p0 = a.lo * b.lo
        p1 = a.lo * b.hi
        p2 = a.hi * b.lo
        p3 = a.hi * b.hi
        lo = np.minimum(np.minimum(p0, p1), np.minimum(p2, p3))
        hi = np.maximum(np.maximum(p0, p1), np.maximum(p2, p3))
        return Iv(_dn(lo), _up(hi))

    def sqr(a):
        l2 = a.lo * a.lo
        h2 = a.hi * a.hi
        lo = np.where(a.lo >= 0, l2, np.where(a.hi <= 0, h2, 0.0))
        hi = np.maximum(l2, h2)
        # propagate NaN explicitly (np.where would hide it in the unused branch)
        bad = np.isnan(a.lo) | np.isnan(a.hi)
        lo = np.where(bad, np.nan, lo)
        return Iv(np.maximum(_dn(lo), 0.0), _up(hi))

    def recip(a):
        ok = (a.lo > 0) | (a.hi < 0)
        with np.errstate(divide="ignore", invalid="ignore"):
            lo = np.where(ok, _dn(1.0 / a.hi), np.nan)
            hi = np.where(ok, _up(1.0 / a.lo), np.nan)
        return Iv(lo, hi)

    def sqrt(a, clip=False):
        """Square root.  clip=True replaces a negative lower endpoint by 0; it may only be
        used where the radicand is mathematically nonnegative on the whole box."""
        lo = np.maximum(a.lo, 0.0) if clip else np.where(a.lo >= 0, a.lo, np.nan)
        with np.errstate(invalid="ignore"):
            rl = np.maximum(_dn(np.sqrt(lo)), 0.0)
            rh = _up(np.sqrt(a.hi))
        rl = np.where(np.isnan(lo), np.nan, rl)
        return Iv(rl, rh)

    def intersect(a, lo, hi):
        return Iv(np.maximum(a.lo, lo), np.minimum(a.hi, hi))

    def mag(a):
        return np.maximum(np.abs(a.lo), np.abs(a.hi))


def _as_iv(c):
    if isinstance(c, Iv):
        return c
    if isinstance(c, (int, Fraction)):
        return Iv.const(c)
    raise TypeError(f"refusing inexact constant {c!r}; use Fraction")


class AD:
    """Interval value with interval partial derivatives (g is None for constants)."""

    __slots__ = ("v", "g")

    def __init__(self, v, g=None):
        self.v = v
        self.g = g

    @staticmethod
    def wrap(c):
        if isinstance(c, AD):
            return c
        return AD(_as_iv(c), None)

    def __add__(a, b):
        b = AD.wrap(b)
        if a.g is None:
            g = b.g
        elif b.g is None:
            g = a.g
        else:
            g = tuple(x + y for x, y in zip(a.g, b.g))
        return AD(a.v + b.v, g)

    __radd__ = __add__

    def __neg__(a):
        return AD(-a.v, None if a.g is None else tuple(-x for x in a.g))

    def __sub__(a, b):
        return a + (-AD.wrap(b))

    def __rsub__(a, b):
        return AD.wrap(b) + (-a)

    def __mul__(a, b):
        b = AD.wrap(b)
        v = a.v * b.v
        if a.g is None and b.g is None:
            g = None
        elif a.g is None:
            g = tuple(a.v * y for y in b.g)
        elif b.g is None:
            g = tuple(b.v * x for x in a.g)
        else:
            g = tuple(a.v * y + b.v * x for x, y in zip(a.g, b.g))
        return AD(v, g)

    __rmul__ = __mul__

    def sqr(a):
        v = a.v.sqr()
        if a.g is None:
            return AD(v, None)
        two_a = a.v + a.v
        return AD(v, tuple(two_a * x for x in a.g))

    def recip(a):
        r = a.v.recip()
        if a.g is None:
            return AD(r, None)
        r2 = r.sqr()
        return AD(r, tuple(-(r2 * x) for x in a.g))

    def __truediv__(a, b):
        return a * AD.wrap(b).recip()

    def __rtruediv__(a, b):
        return AD.wrap(b) * a.recip()

    def sqrt(a, clip=False):
        """Value uses `clip` (see Iv.sqrt); derivatives always use the strict rule
        d sqrt(X) = dX / (2 sqrt(X)) and become NaN unless the root is bounded away
        from 0 on the box."""
        v = a.v.sqrt(clip=clip)
        if a.g is None:
            return AD(v, None)
        ok = v.lo > 0
        two_v = v + v
        inv = Iv(np.where(ok, two_v.lo, np.nan), np.where(ok, two_v.hi, np.nan)).recip()
        return AD(v, tuple(x * inv for x in a.g))


def E_fun(a, b):
    """E(a, b) = a^2/(a+b) on the cone 0 <= a <= b (E(0,0) = 0), for AD inputs.

    Requires 0 <= a <= b at every point of the box (checked by the caller's analysis).
    h = a/(a+b) lies in [0, 1/2]; E = a*h; dE = h(2-h) da - h^2 db.  E is Lipschitz on
    the cone, so the derivative enclosure also serves the mean-value test on boxes that
    touch the corner (0,0) (along a segment, the composite is absolutely continuous)."""
    s = a.v + b.v
    h = Iv(np.zeros_like(s.lo) + 0.0, np.zeros_like(s.lo) + 0.5)
    q = a.v * s.recip()  # NaN where 0 is not excluded
    good = s.lo > 0
    h = Iv(np.where(good, np.maximum(h.lo, q.lo), h.lo), np.where(good, np.minimum(h.hi, q.hi), h.hi))
    h = Iv(np.maximum(h.lo, 0.0), np.minimum(h.hi, 0.5))
    v = a.v * h
    if a.g is None and b.g is None:
        return AD(v, None)
    c_a = h * (Iv.const(2) - h)
    c_b = h.sqr()
    ga = a.g if a.g is not None else None
    gb = b.g if b.g is not None else None
    n = len(ga if ga is not None else gb)
    out = []
    for i in range(n):
        term = None
        if ga is not None:
            term = c_a * ga[i]
        if gb is not None:
            tb = -(c_b * gb[i])
            term = tb if term is None else term + tb
        out.append(term)
    return AD(v, tuple(out))


KEYS = ("0", "1", "2", "01", "02", "12", "012")


class DD:
    """Divided-difference tuple on nodes (x0, x1, x2); entries are AD numbers."""

    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e

    def __getitem__(self, k):
        return self.e[k]

    @staticmethod
    def const(c):
        c = AD.wrap(c)
        z = AD.wrap(0)
        return DD({"0": c, "1": c, "2": c, "01": z, "02": z, "12": z, "012": z})

    @staticmethod
    def ident(x0, x1, x2, g):
        """The tuple of the affine function with values x0,x1,x2 at the nodes and slope g."""
        z = AD.wrap(0)
        return DD({"0": x0, "1": x1, "2": x2, "01": g, "02": g, "12": g, "012": z})

    @staticmethod
    def wrap(c):
        return c if isinstance(c, DD) else DD.const(c)

    def __add__(a, b):
        b = DD.wrap(b)
        return DD({k: a.e[k] + b.e[k] for k in KEYS})

    __radd__ = __add__

    def __neg__(a):
        return DD({k: -a.e[k] for k in KEYS})

    def __sub__(a, b):
        return a + (-DD.wrap(b))

    def __rsub__(a, b):
        return DD.wrap(b) + (-a)

    def __mul__(a, b):
        if not isinstance(b, DD):
            b = AD.wrap(b)
            return DD({k: a.e[k] * b for k in KEYS})
        A, B = a.e, b.e
        return DD({
            "0": A["0"] * B["0"], "1": A["1"] * B["1"], "2": A["2"] * B["2"],
            "01": A["0"] * B["01"] + A["01"] * B["1"],
            "02": A["0"] * B["02"] + A["02"] * B["2"],
            "12": A["1"] * B["12"] + A["12"] * B["2"],
            "012": A["0"] * B["012"] + A["01"] * B["12"] + A["012"] * B["2"],
        })

    __rmul__ = __mul__

    def recip(c):
        C = c.e
        a0, a1, a2 = C["0"].recip(), C["1"].recip(), C["2"].recip()
        a01 = -(C["01"] * a0 * a1)
        a02 = -(C["02"] * a0 * a2)
        a12 = -(C["12"] * a1 * a2)
        a012 = -(a0 * (C["012"] * a2 + C["01"] * a12))
        return DD({"0": a0, "1": a1, "2": a2, "01": a01, "02": a02, "12": a12, "012": a012})

    def sqrt(c):
        C = c.e
        a0, a1, a2 = C["0"].sqrt(), C["1"].sqrt(), C["2"].sqrt()
        a01 = C["01"] / (a0 + a1)
        a02 = C["02"] / (a0 + a2)
        a12 = C["12"] / (a1 + a2)
        a012 = (C["012"] - a01 * a12) / (a0 + a2)
        return DD({"0": a0, "1": a1, "2": a2, "01": a01, "02": a02, "12": a12, "012": a012})


def selftest():
    """Check the floating-point assumptions the soundness argument relies on."""
    tiny = np.float64(2.2250738585072014e-308)
    assert tiny / 2 > 0, "flush-to-zero is active"
    assert np.nextafter(np.float64(1.0), _PI) == 1.0 + 2.0 ** -52
    # correct rounding spot checks (exact rationals via Fraction)
    for x, y in ((0.1, 0.2), (1.0 / 3, 3.0), (2.0 ** 0.5, 2.0 ** 0.5), (1e150, 3e-151), (7.0, 1e-17)):
        for op, fop in ((np.add, lambda p, q: p + q), (np.multiply, lambda p, q: p * q),
                        (np.divide, lambda p, q: p / q), (np.subtract, lambda p, q: p - q)):
            r = op(np.array([x]), np.array([y]))[0]
            ex = fop(Fraction(x), Fraction(y))
            lo, hi = Fraction(float(_dn(r))), Fraction(float(_up(r)))
            assert lo <= ex <= hi
            # round to nearest: r is a nearest double
            assert abs(Fraction(float(r)) - ex) <= min(abs(lo - ex), abs(hi - ex))
    for x in (2.0, 3.0, 0.5, 1e-300, 0.36):
        r = np.sqrt(np.array([x]))[0]
        lo, hi = Fraction(float(_dn(r))), Fraction(float(_up(r)))
        assert lo * lo <= Fraction(x) <= hi * hi
    return True
