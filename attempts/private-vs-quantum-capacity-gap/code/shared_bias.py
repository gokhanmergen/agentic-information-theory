"""Exact sign certificates for the shared-bias private-capacity test.

Run with python3 shared_bias.py. All decimal inputs are rational.
The sign comparisons use only order and squaring of nonnegative numbers.
"""

from fractions import Fraction as F
from math import isqrt


def positive(errors, p, variance=None):
    """None means the limit of the strict test as variance tends to infinity."""
    a, b = 1 - p, p / errors
    beta = (a - (errors - 2) * b) ** 2
    c = 2 * (errors - 2) * b
    j = 4 * a * b / (a + b)
    r2 = ((a - b) / (a + b)) ** 2
    assert beta > c and j > 0
    if variance is None:
        inv_v = c / (c + j)
    else:
        inv_v = (1 + c * variance) / (1 + (c + j) * variance)
    # 2(1 - j/(beta-c)) (1 + sqrt(1 - r^2/v)) > r^2
    scale = 2 * (1 - j / (beta - c))
    radicand = 1 - r2 * inv_v
    assert scale > 0 and radicand > 0
    residual = r2 - scale
    assert residual < 0 or scale**2 * radicand != residual**2
    passes = residual < 0 or scale**2 * radicand > residual**2
    if variance is not None:
        # Independently compare (2) and (3) before cancelling large terms.
        n = 10**40
        floor = isqrt(radicand.numerator * n**2 // radicand.denominator)
        bob = beta / (2 * (1 + beta * variance))
        for root in (F(floor, n), F(floor + 1, n)):
            f = (1 + root) / (2 * inv_v)
            den = 1 + c * variance
            eve = c / (2 * den) + j / (2 * den**2 * f)
            assert (bob > eve if passes else bob < eve)
    return passes


for errors, lo, hi in [
    (3, "0.22662194", "0.22662195"),
    (2, "0.27599385", "0.27599386"),
]:
    assert positive(errors, F(lo))
    assert not positive(errors, F(hi))
    assert positive(errors, F(lo), 10**9)
    assert not positive(errors, F(lo), 0)
    print(f"{errors} errors: root in ({lo}, {hi}), lower endpoint passes at T=10^9")

assert positive(3, F("0.226"), 10)
assert not positive(3, F("0.226"), 0)
assert F("0.15108") < 2 * F("0.22662194") / 3
assert (1 - F("0.13397")) ** 2 > F(3, 4) > (1 - F("0.13398")) ** 2
print("Finite variance comparison and bit error brackets passed")
