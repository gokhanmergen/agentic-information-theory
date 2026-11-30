"""Verify the six-symbol flat-pair contraction and its quantizer consequences."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement

from verify_quinary_flat_pair import aggregate, loss_and_slope
from verify_small_output_contraction import (
    ONE, SCALE, add, log_range, mul, ratio, scale, sub, verify_capacity_ratio,
)


Q = 6
N = Q**2
LOG_Q = log_range(scale(ONE, Q))
HIGH_EXPONENT = 8
LOW_EXPONENT = 40


def prepare(q=Q, degree_one=ratio(19, 4), boundary_ratio=ratio(1089, 1000)):
    total = q*q
    log_q = log_range(scale(ONE, q))
    equality = {(0,)*(q-1)+(1,), (0,)*(q-1)+(q,), (1,)*q}
    profiles = []
    for widths in combinations_with_replacement(range(q+1), q):
        k = sum(widths)
        if k in (0, total) or widths in equality:
            continue
        heights = tuple(sum(width > j for width in widths) for j in range(q))
        profile = Counter((k, width+height, int(j < width))
                          for width in widths for j, height in enumerate(heights))
        log_size = log_range(ratio(total, k))
        squares = sum(x*x for x in widths+heights)
        quadratic = ratio(q*squares-2*k*k, k*k)
        assert mul(quadratic, log_q)[1] < mul(degree_one, log_size)[0]
        boundary = ratio(2*q*k-squares, k*(q-1))
        assert mul(boundary, log_q)[0] > mul(boundary_ratio, log_size)[1]
        profiles.append((profile, log_size))
    return profiles


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 5*(1-2*high) > (1+5*high)*(19+51*high**2)/4
    low = Fraction(1, 2**LOW_EXPONENT)
    assert Fraction(1089, 1000)*(1-low) >= Fraction(1088, 1000)
    assert (1-low)**2 >= Fraction(999, 1000)
    assert log_range(scale(ONE, 2))[1] < ratio(7, 10)[0]
    assert log_range(scale(ONE, 2))[0] > ratio(11, 16)[1]
    assert add(ONE, log_range(scale(ONE, 5)))[1] < ratio(27, 10)[0]
    assert (Fraction(88, 1000)*LOW_EXPONENT*Fraction(11, 16)
            + Fraction(1088, 1000)*Fraction(299, 1000)) > Fraction(27, 10)


def check_middle(profiles, q=Q, high=HIGH_EXPONENT, low=LOW_EXPONENT):
    total = q*q
    log_q = log_range(scale(ONE, q))
    slab = Counter({(q, q+1, 1): q, (q, 1, 0): total-q})
    terms = {term for profile, _ in profiles for term in profile} | set(slab)
    pending = [(SCALE >> high, SCALE-(SCALE >> low), 0)]
    accepted = []
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        values = {term: loss_and_slope(*term, mid, (lo, hi), q) for term in terms}
        capacity, capacity_slope = aggregate(slab, values, total)
        for profile, log_size in profiles:
            divergence, divergence_slope = aggregate(profile, values, total)
            gap = sub(mul(log_size, capacity), mul(log_q, divergence))
            slope = sub(mul(log_size, capacity_slope), mul(log_q, divergence_slope))
            if add(gap, mul((lo-mid, hi-mid), slope))[0] <= 0:
                assert depth < 100 and lo < mid < hi
                pending.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
                break
        else:
            accepted.append(depth)
    return len(accepted), max(accepted)


def prefixes(total, slots, minimum):
    """Leave the last two sizes for an exact monotone count."""
    if slots == 2:
        yield (), total, minimum
        return
    for size in range(minimum, total//slots+1):
        for tail, left, least in prefixes(total-size, slots-1, size):
            yield (size, *tail), left, least


def size_pattern_ranges():
    total = Q**3
    limit = ratio(1711, 1000)
    threshold = scale(sub(log_range(scale(ONE, total)), limit), total)
    weights = [None]+[scale(log_range(scale(ONE, k)), k) for k in range(1, total+1)]
    for first, left, minimum in prefixes(total, Q, 1):
        low, high = minimum, left//2+1
        part_lo = sum(weights[k][0] for k in first)
        part_hi = sum(weights[k][1] for k in first)
        # The sum of the last two k log k terms decreases until they are equal.
        while low < high:
            k = (low+high)//2
            other = left-k
            score_lo = part_lo+weights[k][0]+weights[other][0]
            if score_lo >= threshold[1]:
                low = k+1
            else:
                score_hi = part_hi+weights[k][1]+weights[other][1]
                assert score_hi < threshold[0]
                high = k
        yield first, left, minimum, low


def count_size_patterns():
    count = excluded = 0
    for _, left, minimum, cutoff in size_pattern_ranges():
        count += left//2+1-minimum
        excluded += cutoff-minimum
    return excluded, count


def check_quantizer_bounds():
    verify_capacity_ratio(Q, ratio(1571, 1000))
    log_six_lower = Fraction(17917, 10000)
    assert LOG_Q[0] > ratio(log_six_lower.numerator, log_six_lower.denominator)[1]
    assert log_range(scale(ONE, 5))[1] < ratio(161, 100)[0]
    inverse_scalar = Fraction(1000, 1571)
    inverse_flat = 1/log_six_lower
    assert Fraction(1711, 3000)*(inverse_scalar+2*inverse_flat) < 1
    assert Fraction(161, 1000)*(8*inverse_scalar+2*inverse_flat) < 1


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare()
    assert len(profiles) == 919
    print(f'{len(profiles):,} downsets passed the endpoint coefficient checks.', flush=True)
    intervals, depth = check_middle(profiles)
    print(f'{intervals} accepted intervals, depth {depth}.', flush=True)
    check_quantizer_bounds()
    excluded, patterns = count_size_patterns()
    print(f'{excluded:,} of {patterns:,} positive six-label patterns are excluded.')
