"""Verify all seven-symbol output laws in three input coordinates."""
from fractions import Fraction
from itertools import islice
from math import lcm
from time import perf_counter

import numpy as np

from verify_ternary import SCALE
from verify_seven_symbol_flat_pair import candidate_sizes
from verify_unrestricted_quinary_three_coordinates import (
    SUM_SCALE, concave_slopes, extent_bounds, pair_majorants,
)
from verify_unrestricted_six_symbol_three_coordinates import check_interval, partitions


Q = 7
SLAB = Q**2
N = Q**3
BATCH = 4096


def coefficient_profiles(k, counts, membership, feasible, denominator):
    """Compute prefix maxima within each largest-slice class in bounded memory."""
    eligible_count = 0
    profiles = []
    for largest in range((k+Q-1)//Q, min(k, SLAB)+1):
        tuples = partitions(k-largest, Q-1, maximum=largest)
        first_max = np.zeros(N, dtype=np.int64)
        second_max = np.zeros(N, dtype=np.int64)
        seen = 0
        while batch := list(islice(tuples, BATCH)):
            sizes = np.array([(*row, largest) for row in batch], dtype=np.int64)
            extents = extent_bounds(sizes, Q)
            valid = feasible[sizes, extents].all(axis=1)
            sizes, extents = sizes[valid], extents[valid]
            if len(sizes) == 0:
                continue
            seen += len(sizes)
            d, z = counts[sizes, extents], membership[sizes]
            c1 = d.sum(axis=1, keepdims=True)+denominator*sizes[:, :, None]
            c2 = d+denominator*z.sum(axis=1, keepdims=True)
            for values, upper, total in ((c1, first_max, 3*Q**2*k*denominator),
                                         (c2, second_max, 3*Q*k*denominator)):
                order = np.sort(values.reshape(-1, N), axis=1)[:, ::-1]
                prefix = np.cumsum(order, axis=1)
                assert np.all(prefix[:, -1] == total)
                np.maximum(upper, prefix.max(axis=0), out=upper)
        if seen == 0:
            continue
        eligible_count += seen
        first = concave_slopes([0, *first_max.tolist()])
        second = concave_slopes([0, *second_max.tolist()])
        row = []
        for i, (a, b) in enumerate(zip(first, second)):
            a, b = a/denominator, b/denominator
            common = lcm(a.denominator, b.denominator)
            row.append((common, k*common, int(a*common), int(b*common), common*int(i < k)))
        profiles.append(row)
    assert profiles
    assert max(max(term) for row in profiles for term in row)*3*Q < 2**52
    keys, inverse = np.unique(np.array(profiles, dtype=np.int64).reshape(-1, 5),
                              axis=0, return_inverse=True)
    dtype = np.uint16 if len(keys) <= 2**16 else np.uint32
    return (keys[:, 1:].astype(np.float64), keys[:, 0].astype(np.float64),
            inverse.reshape(-1, N).astype(dtype)), eligible_count


def prepare(sizes):
    tables = pair_majorants(Q)
    groups = {}
    eligible_count = 0
    start = perf_counter()
    for k in sizes:
        if k == SLAB:
            continue
        groups[k], count = coefficient_profiles(k, *tables)
        eligible_count += count
        if k % 10 == 0:
            print(f'Fiber size {k}; {eligible_count:,} eligible tuples; '
                  f'{perf_counter()-start:.1f}s.', flush=True)
    return groups, eligible_count


def minimum_pattern_gap(by_size, sizes):
    """Minimize over seven positive counts summing to N, excluding equal counts."""
    shift = max(0, max(map(abs, by_size)).bit_length()+Q.bit_length()-61)
    infinite = 1 << 62
    previous = np.full(N+1, infinite, dtype=np.int64)
    for used in range(Q):
        current = np.full_like(previous, infinite)
        for size in sizes:
            weight = by_size[size] >> shift
            source = previous[:N+1-size]
            values = np.where(source == infinite, infinite, source+weight)
            np.minimum(current[size:], values, out=current[size:])
            from_equal = used*SLAB+size
            if size != SLAB and from_equal <= N:
                current[from_equal] = min(current[from_equal], weight)
        previous = current
    assert previous[N] != infinite
    return int(previous[N]) << shift


def verify_middle(sizes, groups):
    coefficients = [(SLAB, SLAB+2*Q, 2*Q+1, 1), (SLAB, 2*Q, 1, 0)]
    profile = np.array([0]*SLAB+[1]*(N-SLAB), dtype=np.int64).reshape(1, N)
    reference = coefficients, profile
    pending = [(SCALE >> 15, SCALE-(SCALE >> 18), 0)]
    accepted = []
    checked = 0
    tick = perf_counter()
    while pending:
        lo, hi, depth = pending.pop()
        by_size = check_interval(groups, reference, 1, lo, hi, Q)
        bound = minimum_pattern_gap(by_size, sizes)
        checked += 1
        if checked == 1 or checked % 15 == 0:
            print(f'{checked} nodes, {len(accepted)} accepted, depth {depth}, '
                  f'{perf_counter()-tick:.1f}s.', flush=True)
        if bound > 0:
            accepted.append((depth, bound))
        else:
            mid = (lo+hi)//2
            assert depth < 45 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return (len(accepted), max(d for d, _ in accepted),
            Fraction(min(v for _, v in accepted), SLAB*N*SUM_SCALE))


if __name__ == '__main__':
    assert Fraction(1, 2**15) < Fraction(1, N*(Q-1)*(3+Q-1))
    assert Fraction(154, 10*2**18) < Fraction(Q, N*N)
    sizes = candidate_sizes()
    assert sizes == tuple(range(9,104))
    groups, count = prepare(sizes)
    print(f'{count:,} eligible tuples, {sum(len(v[2]) for v in groups.values()):,} profiles, '
          f'{sum(len(v[0]) for v in groups.values()):,} terms.', flush=True)
    print(verify_middle(sizes, groups), flush=True)
