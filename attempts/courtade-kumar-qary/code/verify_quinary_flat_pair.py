"""Exact contraction certificate for uniform subsets of the five-by-five grid."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement

from verify_small_output_contraction import (
    ONE, SCALE, add, count_quinary_size_patterns, divide, log_range,
    mul, phi, ratio, scale, sub, verify_capacity_ratio,
)


Q = 5
N = Q**2
LOG_Q = log_range(scale(ONE, Q))
HIGH_EXPONENT = 7
LOW_EXPONENT = 60


def loss_and_slope(k, d, member, midpoint, interval, q=Q):
    """Enclose phi of the likelihood at the midpoint and its slope on the interval."""
    x = (midpoint, midpoint)
    s = sub(ONE, x)
    marginal = ratio(q*d, k)
    membership = ratio(q*q*member, k)
    likelihood = add(mul(s, s), add(mul(marginal, mul(x, s)),
                                    mul(membership, mul(x, x))))

    x_range = interval
    s_range = sub(ONE, x_range)
    likelihood_range = add(mul(s_range, s_range),
                           add(mul(marginal, mul(x_range, s_range)),
                               mul(membership, mul(x_range, x_range))))
    slope = add(scale(s_range, -2), add(mul(marginal, sub(ONE, scale(x_range, 2))),
                                         scale(mul(membership, x_range), 2)))
    return phi(likelihood), mul(slope, log_range(likelihood_range))


def prepare():
    """Enumerate proper nonempty downsets apart from the equality shapes."""
    equality = {(0, 0, 0, 0, 1), (0, 0, 0, 0, Q), (1,)*Q}
    profiles = []
    for widths in combinations_with_replacement(range(Q+1), Q):
        k = sum(widths)
        if k in (0, N) or widths in equality:
            continue
        heights = tuple(sum(width > j for width in widths) for j in range(Q))
        profile = Counter((k, width+height, int(j < width))
                          for width in widths for j, height in enumerate(heights))
        log_size = log_range(ratio(N, k))
        marginal_squares = sum(x*x for x in widths+heights)
        quadratic = ratio(Q*marginal_squares - 2*k*k, k*k)
        assert mul(quadratic, LOG_Q)[1] < mul(ratio(15, 4), log_size)[0]
        boundary = ratio(2*Q*k - marginal_squares, k*(Q-1))
        assert mul(boundary, LOG_Q)[0] > mul(ratio(109, 100), log_size)[1]
        profiles.append((profile, log_size))
    assert len(profiles) == 247
    return profiles


def aggregate(profile, values, total=N):
    value = (0, 0)
    slope = (0, 0)
    for term, multiplicity in profile.items():
        v, d = values[term]
        value = add(value, scale(v, multiplicity))
        slope = add(slope, scale(d, multiplicity))
    # Divide by the number of output words. The density has mean one.
    return divide(value, total), divide(slope, total)


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 4*(1-2*high) > (1+4*high)*(15+33*high**2)/4
    low = Fraction(1, 2**LOW_EXPONENT)
    assert Fraction(109, 100)*(1-low) > Fraction(217, 200)
    assert Fraction(17, 200)*LOW_EXPONENT*Fraction(11, 16) > Fraction(217, 200)+Fraction(12, 5)
    assert log_range(scale(ONE, 2))[0] > ratio(11, 16)[1]
    assert log_range(ratio(5, 2))[1] < SCALE
    assert add(ONE, log_range(scale(ONE, 4)))[1] < ratio(12, 5)[0]


def check_middle(profiles):
    # A slab is the product of a point and the uniform law. Its divergence is C_5.
    slab = Counter({(Q, Q+1, 1): Q, (Q, 1, 0): N-Q})
    terms = {term for profile, _ in profiles for term in profile} | set(slab)
    pending = [(SCALE >> HIGH_EXPONENT, SCALE-(SCALE >> LOW_EXPONENT), 0)]
    accepted = 0
    max_depth = 0
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        values = {term: loss_and_slope(*term, mid, (lo, hi)) for term in terms}
        capacity, capacity_slope = aggregate(slab, values)
        for profile, log_size in profiles:
            divergence, divergence_slope = aggregate(profile, values)
            gap = sub(mul(log_size, capacity), mul(LOG_Q, divergence))
            slope = sub(mul(log_size, capacity_slope), mul(LOG_Q, divergence_slope))
            if add(gap, mul((lo-mid, hi-mid), slope))[0] <= 0:
                assert depth < 100 and lo < mid < hi
                pending.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
                break
        else:
            accepted += 1
            max_depth = max(max_depth, depth)
    return accepted, max_depth


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare()
    print(f'{len(profiles)} compressed shapes passed the endpoint coefficient checks.', flush=True)
    accepted, depth = check_middle(profiles)
    print(f'{accepted} accepted noise intervals, depth {depth}.', flush=True)
    # Verify the scalar ceiling used in the final three-coordinate calculation.
    verify_capacity_ratio(Q, ratio(1393, 1000))
    assert LOG_Q[0] > ratio(8047, 5000)[1]
    assert Fraction(153, 300)*(Fraction(1000, 1393)+2*Fraction(5000, 8047)) < 1
    excluded, patterns = count_quinary_size_patterns(ratio(153, 100))
    assert excluded == 86172
    print(f'{excluded:,} of {patterns:,} positive five-label size patterns are excluded.')
