"""Verify the two-coordinate bound for seven symbols using column compression."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement

from verify_fibers import check_middle, quadratic_coefficient, signed_profiles
from verify_ternary import SCALE

Q = 7
N = Q * Q
LINE = (((Q, 1, 0), N - Q), ((Q, Q + 1, 1), Q))


def nested_profiles():
    profiles = defaultdict(set)
    greatest_internal_edges = 0
    for lengths in combinations_with_replacement(range(Q + 1), Q):
        k = sum(lengths)
        if not k:
            continue
        columns = tuple(Q - bisect_right(lengths, j) for j in range(Q))
        counts = Counter((k, length + column, int(j < length))
                         for length in lengths for j, column in enumerate(columns))
        profile = tuple(sorted(counts.items()))
        profiles[k].add(profile)
        if k == Q:
            is_line = Q in lengths or Q in columns
            assert (profile == LINE) == is_line
            if not is_line:
                internal_edges = sum(d * (d - 1) for d in lengths + columns)
                greatest_internal_edges = max(greatest_internal_edges, internal_edges)
    assert greatest_internal_edges == 32
    assert sum(map(len, profiles.values())) == 1779
    return {k: sorted(shapes) for k, shapes in profiles.items()}


def unbalanced_partitions():
    def extend(remaining, slots, minimum):
        if slots == 1:
            if remaining >= minimum:
                yield (remaining,)
            return
        for first in range(minimum, remaining // slots + 1):
            for tail in extend(remaining - first, slots - 1, first):
                yield (first, *tail)

    partitions = [sizes for length in range(1, Q + 1)
                  for sizes in extend(N, length, 1) if sizes != (Q,) * Q]
    assert len(partitions) == 16474
    return partitions


def check_quadratic(profiles, partitions):
    best = {k: max(quadratic_coefficient(Q, profile) for profile in choices)
            for k, choices in profiles.items()}
    reference = quadratic_coefficient(Q, LINE)
    assert reference == Fraction(6, 7)
    competing = max(quadratic_coefficient(Q, profile)
                    for profile in profiles[Q] if profile != LINE)
    assert reference - competing == Fraction(10, 49)
    assert Q * reference - max(sum(best[k] for k in sizes) for sizes in partitions) == Fraction(3, 14)


if __name__ == '__main__':
    profiles = nested_profiles()
    partitions = unbalanced_partitions()
    check_quadratic(profiles, partitions)
    endpoints = (SCALE >> 18, SCALE - (SCALE >> 30))
    differences = signed_profiles(Q, profiles, LINE)
    intervals, depth, gap = check_middle(Q, endpoints, differences, partitions)
    print('1,779 nested-fiber profiles, 16,474 unbalanced size partitions.')
    print(f'{intervals} intervals, maximum bisection depth {depth}.')
    print(f'Smallest certified gap in nats: {Fraction(gap, Q * N * SCALE)}.')
