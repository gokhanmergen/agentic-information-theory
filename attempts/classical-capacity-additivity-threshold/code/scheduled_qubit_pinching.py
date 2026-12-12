"""Exact box certificates for the one-sided radius-1/2 proof. Python 3.9+."""
from fractions import Fraction as F
from functools import lru_cache
from math import expm1


@lru_cache(None)
def log_bounds(x):
    """Enclose log(x) by range reduction and the atanh series."""
    assert x > 0
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    if x > 2:
        k = x.numerator.bit_length() - x.denominator.bit_length()
        if 2**k > x:
            k -= 1
        lo, hi = log_bounds(x / 2**k)
        a, b = log_bounds(F(2))
        return lo + k*a, hi + k*b
    u = (x - 1) / (x + 1)
    # Round each positive term down to the same denominator.
    scale = 10**12
    t = u
    total = 0
    for j in range(12):
        total += (2*scale*t) // (2*j + 1)
        t *= u*u
    # 2*(1/3)^25 / (25*(1-1/9)) < 1/scale.
    return F(total, scale), F(total + 13, scale)


def upper(x):
    return log_bounds(F(x))[1]


@lru_cache(None)
def g(a, d):
    return upper(1+d/a)/d + upper(1+a/d)/a


def entropy(x, side):
    return sum(t*log_bounds(1/t)[side] for t in (x, 1-x) if t)


@lru_cache(None)
def gain(r, y):
    p = 1/(1+r)
    q = 1-p
    if y == 1:
        return log_bounds(1/r)[0]/(1-r)
    return (entropy(q, 0)-entropy(y*q, 1))/(q*(1-y)*(1-r*y))


def steering(r0, r1, y0, y1):
    c = r0*y0/(1+r0*(1-y0))
    d = r0+2*c
    return gain(r1, y1) > max(g(F(1), d), g(F(3), r0),
                              g(F(2), r0+c), (g(F(1), r0)+g(F(3), d))/2)


@lru_cache(None)
def row_bound(r, y):
    # X increases in r and decreases in y on this rectangle.
    X = 4*r*(1-y)*(1-r*y)
    result = 0
    for a, b in [(F(1), F(11, 4)), (F(5, 4), F(5, 2)), (F(3, 2), F(2))]:
        h = g(b, r)
        # The float only suggests a rational point of tangency.
        guess = F(round(10**7*float(a*a)/expm1(float(a*h))), 10**7)
        t = min(X, a*a, guess)
        assert 0 < t <= a*a
        slope = max(h, upper(1+a*a/t)/a)
        result = max(result, slope+a*upper(1+t/(a*a))/X)
    return result


def rows(r0, r1, y0, y1):
    return gain(r1, y1) > row_bound(r0, y1)


@lru_cache(None)
def excess(u, v):
    s = F(1, 4)+F(3, 4)*v
    return (F(41, 100)*u + F(5, 16)*u*u/(1-u)
            + sum((s**k-F(1, 4)**k)/(2*k*(2*k-1)) for k in range(1, 5)))


def moderate(u0, u1, v0, v1):
    E = excess(u0, v0)
    diff = E+E**2/2+E**3/6+E**4/24-u1*v1
    return diff > 0 and diff**2 > (1+3*v1)*u1*v1/4


def cover(test, left, right, low, high, depth=0):
    if test(left, right, low, high):
        return 1
    if depth >= 40:
        raise ArithmeticError((test.__name__, left, right, low, high))
    mid, half = (left+right)/2, (low+high)/2
    if test is moderate:
        vertical = 4*(right-left) > high-low
    else:
        vertical = (right-left) > left*(high-low)
    if vertical:
        return (cover(test, left, mid, low, high, depth+1)
                + cover(test, mid, right, low, high, depth+1))
    return (cover(test, left, right, low, half, depth+1)
            + cover(test, left, right, half, high, depth+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert F(2, 3**25)*F(9, 8)/25 < F(1, 10**12)
    assert log_bounds(F(128))[0] > F(24, 5)
    assert upper(4) + (1 + upper(2) + F(1, 512))/2 < F(12, 5)
    assert F(3, 8)*log_bounds(F(3))[0] > F(41, 100)
    assert upper(2) < F(7, 10) and log_bounds(F(3, 2))[0] > F(2, 5)
    R, m, t = F(13, 20), F(19, 40), F(36, 125)
    assert R*(1-R)/2 < t/2
    assert R**2*(R**2-m**2)-t**2 == F(3771, 16000000)
    print("moderate", cover(moderate, F(0), F(1, 4), F(1, 10), F(1)))
    for left, right, split in [(F(1, 128), F(1, 64), F(1, 2)),
                               (F(1, 64), F(1, 16), F(19, 40)),
                               (F(1, 16), F(1, 3), F(43, 100))]:
        print(left, right, "rows", cover(rows, left, right, F(0), split),
              "steering", cover(steering, left, right, split, F(1)))
