"""Verify the two-coordinate comparison for eight symbols."""
from fractions import Fraction
from functools import partial

from verify_fibers import check_middle, quadratic_coefficient, signed_profiles
from verify_seven_symbols import nested_profiles
from verify_ternary import SCALE

def partition_minimum(q, weights):
    """Minimize total cost over q sizes, excluding the all-q pattern."""
    n = q * q
    costs = [0] + [weights[k] for k in range(1, n + 1)]
    unbalanced = {}
    for slots in range(q):
        next_unbalanced = {}
        for total in range(n + 1):
            candidate = min((unbalanced[total - size] + costs[size]
                             for size in range(total + 1) if total - size in unbalanced),
                            default=None)
            size = total - slots * q
            if 0 <= size <= n and size != q:
                from_balanced = slots * costs[q] + costs[size]
                if candidate is None or from_balanced < candidate:
                    candidate = from_balanced
            if candidate is not None:
                next_unbalanced[total] = candidate
        unbalanced = next_unbalanced
    return unbalanced[n]


def verify(q, profile_count, internal_edges, gaps, high_exponent, low_exponent):
    n = q * q
    line = (((q, 1, 0), n - q), ((q, q + 1, 1), q))
    profiles = nested_profiles(q, profile_count, internal_edges)
    reference = quadratic_coefficient(q, line)
    assert reference == Fraction(q - 1, q)
    best = {k: max(quadratic_coefficient(q, shape) for shape in choices)
            for k, choices in profiles.items()}
    competitor = max(quadratic_coefficient(q, shape)
                     for shape in profiles[q] if shape != line)
    unbalanced = q * reference + partition_minimum(q, {k: -v for k, v in best.items()})
    assert (reference - competitor, unbalanced) == gaps
    endpoints = (SCALE >> high_exponent, SCALE - (SCALE >> low_exponent))
    differences = signed_profiles(q, profiles, line)
    intervals, depth, gap = check_middle(q, endpoints, differences, aggregate=partial(partition_minimum, q))
    print(f'{profile_count:,} nested-fiber profiles. All unbalanced size patterns checked by recurrence.')
    print(f'{intervals} intervals, maximum bisection depth {depth}.')
    print(f'Smallest certified nested-profile gap in nats: {Fraction(gap, q * n * SCALE)}.')


if __name__ == '__main__':
    verify(q=8, profile_count=6562, internal_edges=44, gaps=(Fraction(3, 16), Fraction(7, 36)),
           high_exponent=18, low_exponent=32)
