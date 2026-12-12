"""Rational certificates for the two-qubit privacy gap. Run with python3."""

from fractions import Fraction as F
from functools import lru_cache


def ln_bounds(x):
    """For 1 <= x <= 2, sum 16 atanh terms and bound the positive tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**j / j for j in range(1, 32, 2))
    return lo, lo + 2 * z**33 / (33 * (1 - z*z))


LN2_LO, LN2_HI = ln_bounds(F(2))
SCALE = 10**16


@lru_cache(None)
def log2_bounds(x):
    """Range reduction is exact. Round both bounds outwards."""
    x = F(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    lo, hi = ln_bounds(x / F(2)**k)
    return (k + F((SCALE * lo) // LN2_HI, SCALE),
            k - F((-SCALE * hi) // LN2_LO, SCALE))


def entropy(p, upper):
    i = 0 if upper else 1
    return -p * log2_bounds(p)[i] - (1-p) * log2_bounds(1-p)[i]


def slope(p, upper):
    return log2_bounds((1-p)/p)[int(upper)]


def central():
    # x0 = (3-sqrt(5))/4 and h(p0)+p0=1.
    xl, xh = F("0.19098300562505"), F("0.19098300562506")
    pl, ph = F("0.22709219521934"), F("0.22709219521935")
    assert (3-4*xh)**2 < 5 < (3-4*xl)**2
    assert entropy(pl, True) + pl < 1 < entropy(ph, False) + ph
    cl = (F(1, 3)-ph)*slope(xh, False)
    ch = (F(1, 3)-pl)*slope(xl, True)
    assert F("0.221271153091") < cl < ch < F("0.221271153092")
    assert F(".253") < 1 - ch/(1-entropy(xh, True))
    assert 1 - cl/(1-entropy(xl, False)) < F(".254")
    # Coarse bounds used to the left of m=1.9 and near m=2.
    assert log2_bounds(F("1.9"))[1] * F(".235") < cl
    assert 1-entropy(F(".235"), False) < cl
    assert F(".69") < LN2_LO < LN2_HI < F(".70")
    assert slope(F(".231"), False) > F("1.7")
    assert slope(F(".225"), True) < F("1.8")
    assert F(".225") < xl + F(".253")*(1/F("3.04")-xl)
    assert xh + F(".254")*(1/F("2.9")-xh) < F(".231")
    assert (1-entropy(xl, False))/(1/F("3.04")-xh) < F("2.16")
    assert F(".225")/F("1.40") > F(".254")*F("2.8")/F("2.9")**2
    assert F(".231")/5 < F(".253")*F("2.7")/F("3.04")**2
    print("0.221271153091 < C < 0.221271153092; central bounds passed")


def check_interval(left, right):
    # q proportional to (1,1,t^2). Upper bounds at opposite endpoints.
    m = (2+left)**2 / (2+left**2)
    A = 1 / (1+m)
    d = 2+right**2
    H = log2_bounds(d)[1] - 2*right**2*log2_bounds(right)[0]/d
    z = m-2
    x = F(".191") / (1 + F(".9")*z + F(".47")*z*z)
    assert F(".08") <= x < F(1, 4)
    L = (1-entropy(x, False))/(A-x)
    target = F(".221271")
    u = A - target/L
    assert x*H < target and x < u < A
    assert entropy(u, True) + u*H < 1, (left, right)
    assert slope(u, False) + H > L


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate assertions")
    central()
    for i in range(2, 100):
        check_interval(F(i, 100), F(i+1, 100))
    print("All 98 intervals covering [1/50, 1] passed")
