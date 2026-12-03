"""Verify all eight-symbol output laws in three input coordinates."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from itertools import islice
from math import lcm
from time import perf_counter

import numpy as np

from verify_ternary import ONE, SCALE, add, divide, log_range, mul, ratio, scale, sub
from verify_small_output_contraction import phi
from verify_eight_symbol_flat_pair import candidate_sizes
from verify_unrestricted_quinary_three_coordinates import (
    SUM_SCALE, concave_slopes, extent_bounds, pair_majorants,
)
from verify_unrestricted_six_symbol_three_coordinates import check_interval, partitions


Q = 8
SLAB = Q**2
N = Q**3
BATCH = 4096
PREFIX_SCALE = 1 << 20
LARGEST_ENUMERATED = 89


def coefficient_profiles(k, counts, membership, feasible, denominator, q=Q, omit_slab=False,
                         largest_slice=None, prefix_scale=PREFIX_SCALE):
    """Compute prefix maxima within each largest-slice class in bounded memory."""
    total = q**3
    maximum = min(k-int(omit_slab), q*q)
    assert not omit_slab or k==q*q
    eligible_count = 0
    profiles = []
    largest_values = range((k+q-1)//q, maximum+1)
    if largest_slice is not None:
        assert largest_slice in largest_values
        largest_values = (largest_slice,)
    for largest in largest_values:
        tuples = partitions(k-largest, q-1, maximum=largest)
        first_max = np.zeros(total, dtype=np.int64)
        second_max = np.zeros(total, dtype=np.int64)
        seen = 0
        while batch := list(islice(tuples, BATCH)):
            sizes = np.array([(*row, largest) for row in batch], dtype=np.int64)
            extents = extent_bounds(sizes, q)
            valid = feasible[sizes, extents].all(axis=1)
            sizes, extents = sizes[valid], extents[valid]
            if len(sizes) == 0:
                continue
            seen += len(sizes)
            d, z = counts[sizes, extents], membership[sizes]
            c1 = d.sum(axis=1, keepdims=True)+denominator*sizes[:, :, None]
            c2 = d+denominator*z.sum(axis=1, keepdims=True)
            for values, upper, expected_sum in ((c1, first_max, 3*q**2*k*denominator),
                                         (c2, second_max, 3*q*k*denominator)):
                order = values.reshape(-1, total)
                order.sort(axis=1)
                prefix = order[:, ::-1]
                np.cumsum(prefix, axis=1, out=prefix)
                assert np.all(prefix[:, -1] == expected_sum)
                np.maximum(upper, prefix.max(axis=0), out=upper)
        if seen == 0:
            continue
        eligible_count += seen
        # Round each prefix upward at a common scale before taking its
        # concave envelope. The total remains exactly representable.
        first = concave_slopes([0, *(-(-v*prefix_scale//denominator)
                                      for v in first_max.tolist())])
        second = concave_slopes([0, *(-(-v*prefix_scale//denominator)
                                       for v in second_max.tolist())])
        row = []
        for i, (a, b) in enumerate(zip(first, second)):
            a, b = a/prefix_scale, b/prefix_scale
            common = lcm(a.denominator, b.denominator)
            row.append((common, k*common, int(a*common), int(b*common), common*int(i < k)))
        profiles.append(row)
    if not profiles and largest_slice is not None:
        return None, 0
    assert profiles
    assert max(max(term) for row in profiles for term in row)*3*q < 2**52
    keys, inverse = np.unique(np.array(profiles, dtype=np.int64).reshape(-1, 5),
                              axis=0, return_inverse=True)
    dtype = np.uint16 if len(keys) <= 2**16 else np.uint32
    return (keys[:, 1:].astype(np.float64), keys[:, 0].astype(np.float64),
            inverse.reshape(-1, total).astype(dtype)), eligible_count


@cache
def slice_tables():
    tables = pair_majorants(Q)
    # The exact batch prefix sums fit in signed int64 before any rescaling.
    assert 3*Q**2*(N-1)*tables[-1] < 2**63
    return tables


def profiles_for_size(size):
    return coefficient_profiles(size, *slice_tables())


def prepare(sizes):
    enumerated = tuple(k for k in sizes if k <= LARGEST_ENUMERATED and k != SLAB)
    groups = {}
    eligible = 0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for size, (profiles, count) in zip(enumerated, pool.map(profiles_for_size, enumerated)):
            groups[size] = profiles
            eligible += count
    return groups, eligible


def minimum_pattern_gap(by_size, sizes, q=Q):
    """Minimize over positive counts summing to the cube size, excluding equal counts."""
    slab, total = q*q, q**3
    assert by_size[slab] == 0
    shift = max(0, max(map(abs, by_size)).bit_length()+q.bit_length()-61)
    infinite = 1 << 62
    previous = np.full(total+1, infinite, dtype=np.int64)
    for used in range(q):
        current = np.full_like(previous, infinite)
        for size in sizes:
            weight = by_size[size] >> shift
            source = previous[:total+1-size]
            values = np.where(source == infinite, infinite, source+weight)
            np.minimum(current[size:], values, out=current[size:])
            from_equal = used*slab+size
            if size != slab and from_equal <= total:
                current[from_equal] = min(current[from_equal], weight)
        previous = current
    assert previous[total] != infinite
    return int(previous[total]) << shift


def entropy_factors(sizes):
    # g_k = k F_slab - SLAB F_A. The normalized flat-pair contraction
    # gives g_k >= k F_slab (1 - B log(N/k)) for every size.
    inverse_scalar = Fraction(1000, 1851)
    inverse_flat = Fraction(10000, 20794)
    factor = (inverse_scalar+2*inverse_flat)/3
    bound = ratio(factor.numerator, factor.denominator)
    data = {}
    for k in sizes:
        entropy = log_range(ratio(N, k))
        data[k] = (sub(ONE, mul(bound, entropy))[0], entropy[1])
    return data


def capacity(point):
    left = (SCALE+(Q-1)*point,)*2
    right = (SCALE-point,)*2
    return divide(add(phi(left), scale(phi(right), Q-1)), Q)


def interval_gaps(groups, reference, factors, lo, hi):
    gaps = check_interval(groups, reference, 1, lo, hi, Q)
    cap_lo, cap_hi = max(0, capacity(lo)[0]), capacity(hi)[1]
    for k, (factor, entropy) in factors.items():
        c = cap_lo if factor >= 0 else cap_hi
        flat_pair_gap = k*SLAB*SUM_SCALE*factor*c//SCALE**2
        noiseless_gap = k*SLAB*SUM_SCALE*(cap_lo-entropy)//SCALE
        gap = max(flat_pair_gap, noiseless_gap)
        if k in groups or k == SLAB:
            gaps[k] = max(gaps[k], gap)
        else:
            gaps[k] = gap
    return gaps


def verify_middle(sizes, groups):
    coefficients = [(SLAB, SLAB+2*Q, 2*Q+1, 1), (SLAB, 2*Q, 1, 0)]
    profile = np.array([0]*SLAB+[1]*(N-SLAB), dtype=np.int64).reshape(1, N)
    reference = coefficients, profile
    factors = entropy_factors(sizes)
    pending = [(SCALE >> 16, SCALE-(SCALE >> 20), 0)]
    accepted = []
    checked = 0
    tick = perf_counter()
    while pending:
        lo, hi, depth = pending.pop()
        by_size = interval_gaps(groups, reference, factors, lo, hi)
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
    assert Fraction(1, 2**16) < Fraction(1, N*(Q-1)*(3+Q-1))
    assert Fraction(17, 2**20) < Fraction(Q, N*N)
    sizes = candidate_sizes()
    assert sizes == tuple(range(9, 142))
    groups, count = prepare(sizes)
    assert count == 9_824_432
    print(f"{count:,} eligible tuples, {sum(len(v[2]) for v in groups.values()):,} profiles, "
          f"{sum(len(v[0]) for v in groups.values()):,} terms.", flush=True)
    print(verify_middle(sizes, groups), flush=True)
