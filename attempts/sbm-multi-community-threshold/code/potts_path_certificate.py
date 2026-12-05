"""Exact rational certificate for the five-community example in the attempt."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, floor

Q_COUNT = 5
LAMBDA = Q(13, 20)
DEGREE = Q(447, 200)
P_LO, P_HI = Q(3339275518, 10**10), Q(3339275520, 10**10)
TERMS = 12
PATH_CUTOFF = 8
SCALE = 10**20


def log_series(x):
    """Enclose log(x) for 1 <= x <= 2 by the atanh series."""
    z = (x - 1) / (x + 1)
    square = z * z
    power = z
    partial = Q(0)
    for i in range(TERMS):
        partial += 2 * power / (2 * i + 1)
        power *= square
    tail = 2 * power / ((2 * TERMS + 1) * (1 - square))
    return partial, partial + tail


LOG_TWO = log_series(Q(2))


@cache
def log_interval(x):
    """Range reduce and round both endpoints outward to fixed denominator."""
    assert x > 0
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x > 2:
        x /= 2
        exponent += 1
    low, high = log_series(x)
    shifts = [exponent * value for value in LOG_TWO]
    low += min(shifts)
    high += max(shifts)
    return Q(floor(low * SCALE), SCALE), Q(ceil(high * SCALE), SCALE)


@cache
def entropy(x):
    """F(x) for the five-state one-heavy-color distribution."""
    first = 1 + (Q_COUNT - 1) * x
    rest = 1 - x
    first_bounds = log_interval(first)
    rest_bounds = log_interval(rest) if rest else (Q(0), Q(0))
    return tuple(
        (first * a + (Q_COUNT - 1) * rest * b) / Q_COUNT
        for a, b in zip(first_bounds, rest_bounds)
    )


@cache
def scaled_entropy(x):
    if x == 0:
        limit = Q(Q_COUNT - 1, 2)
        return limit, limit
    return tuple(value / x**2 for value in entropy(x))


def scaled_entropy_tangent_lower(lo, hi):
    center = (lo + hi) / 2
    value_lo, value_hi = scaled_entropy(center)
    ratio = (1 + (Q_COUNT - 1) * center) / (1 - center)
    deriv_lo, deriv_hi = log_interval(ratio)
    factor = Q(Q_COUNT - 1, Q_COUNT) / center**2
    slope_lo = factor * deriv_lo - 2 * value_hi / center
    slope_hi = factor * deriv_hi - 2 * value_lo / center
    return value_lo + min(slope_hi * (lo - center), slope_lo * (hi - center))


def certify_parameter_point():
    _, high = log_interval(P_LO / DEGREE)
    assert high + DEGREE - P_LO < 0
    low, _ = log_interval(P_HI / DEGREE)
    assert low + DEGREE - P_HI > 0

    x = Q(9, 20)
    assert DEGREE * entropy(LAMBDA * x)[0] > Q(10007, 10000) * entropy(x)[1]
    assert DEGREE * LAMBDA**2 > 2 * log_interval(Q(Q_COUNT - 1))[1] / (Q_COUNT - 1)

    # Eq. (224) of Gu–Polyanskiy is also inconclusive here.
    coefficient_lo = (
        Q(Q_COUNT - 1, Q_COUNT)
        * log_interval(Q(Q_COUNT, Q_COUNT - 1))[0]
        / log_interval(Q(Q_COUNT))[1]
        + Q(1, Q_COUNT)
    )
    cross = (1 + (Q_COUNT - 1) * LAMBDA) * (1 - LAMBDA)
    # sqrt(cross) < 9/8 bounds the two-square-root expression from below.
    assert cross < Q(9, 8)**2
    square_lo = 2 + (Q_COUNT - 2) * LAMBDA - 2 * Q(9, 8)
    assert DEGREE * square_lo * coefficient_lo > 1

    weights = [
        (LAMBDA**i, P_HI ** (i - 1) * LAMBDA ** (2 * i))
        for i in range(1, PATH_CUTOFF + 1)
    ]
    # F(t*x) <= t*F(x) by convexity and F(0)=0.
    tail = LAMBDA * (P_HI * LAMBDA) ** PATH_CUTOFF / (1 - P_HI * LAMBDA)
    target = Q(9999, 10000)
    stack = [(Q(0), Q(1), 0)]
    covered = 0
    while stack:
        lo, hi, depth = stack.pop()
        denominator = scaled_entropy_tangent_lower(lo, hi)
        # Convexity of scaled_entropy gives the endpoint upper bounds.
        numerator = sum(
            weight * max(scaled_entropy(t * lo)[1], scaled_entropy(t * hi)[1])
            for t, weight in weights
        )
        upper = (DEGREE - P_LO) * (numerator + tail * denominator)
        if denominator > 0 and upper < target * denominator:
            covered += 1
            continue
        assert depth < 16, (lo, hi)
        mid = (lo + hi) / 2
        stack.extend([(lo, mid, depth + 1), (mid, hi, depth + 1)])
    print(f"Certified rho < {target} on {covered} dyadic intervals.")
    print("Certified failure of the three comparison criteria.")


if __name__ == "__main__":
    certify_parameter_point()
