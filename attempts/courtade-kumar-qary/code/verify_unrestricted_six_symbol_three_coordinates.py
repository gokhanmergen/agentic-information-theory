"""Verify the unequal six-symbol patterns above the flat-pair entropy ceiling."""
from fractions import Fraction
from math import lcm
from time import perf_counter

import numpy as np

from verify_ternary import SCALE, log_range, ratio
from verify_six_symbol_flat_pair import size_pattern_ranges
from verify_unrestricted_quinary_three_coordinates import (
    SUM_SCALE, basis, binary64, concave_slopes, extent_bounds, pair_majorants,
    sum_upper, term_enclosures, upper, vector_enclosures,
)


Q = 6
SLAB = Q**2
N = Q**3


def candidate_patterns():
    balanced = (SLAB,)*Q
    result = []
    for prefix, left, _, cutoff in size_pattern_ranges():
        for k in range(cutoff, left//2+1):
            pattern = (*prefix, k, left-k)
            if pattern != balanced:
                result.append(pattern)
    assert len(result) == 196861
    return np.array(result, dtype=np.int64)


def partitions(total, slots, minimum=0, maximum=SLAB):
    if slots == 1:
        if minimum <= total <= maximum:
            yield (total,)
        return
    for first in range(max(minimum, total-(slots-1)*maximum), min(maximum, total//slots)+1):
        for tail in partitions(total-first, slots-1, first, maximum):
            yield (first, *tail)


def grouped_slopes(k, q, vectors, limits, counts, membership, denominator):
    total = q**3
    d, z = counts[vectors, limits], membership[vectors]
    c1 = d.sum(axis=1, keepdims=True)+denominator*vectors[:, :, None]
    c2 = d+denominator*z.sum(axis=1, keepdims=True)
    prefix_one = np.cumsum(np.sort(c1.reshape(-1, total), axis=1)[:, ::-1], axis=1)
    prefix_two = np.cumsum(np.sort(c2.reshape(-1, total), axis=1)[:, ::-1], axis=1)
    assert np.all(prefix_one[:, -1] == 3*q**2*k*denominator)
    assert np.all(prefix_two[:, -1] == 3*q*k*denominator)
    for largest in sorted(set(vectors[:, -1].tolist())):
        mask = vectors[:, -1] == largest
        first = concave_slopes([0, *prefix_one[mask].max(axis=0).tolist()])
        second = concave_slopes([0, *prefix_two[mask].max(axis=0).tolist()])
        yield first, second


def prepare(required):
    counts, membership, feasible, denominator = pair_majorants(Q)
    groups = {}
    eligible_count = 0
    for k in sorted(required):
        vectors = np.array(list(partitions(k, Q)), dtype=np.int64)
        limits = extent_bounds(vectors, Q)
        valid = feasible[vectors, limits].all(axis=1)
        vectors, limits = vectors[valid], limits[valid]
        eligible_count += len(vectors)
        # Within each class the largest input slice has the same size.
        # Majorize each coefficient separately and put the slopes in rank order.
        profiles = []
        for first, second in grouped_slopes(k, Q, vectors, limits, counts, membership, denominator):
            row = []
            for index, (a, b) in enumerate(zip(first, second)):
                common = lcm(a.denominator, b.denominator)
                denom = denominator*common
                row.append((denom, k*denom, int(a*common), int(b*common), denom*int(index < k)))
            profiles.append(row)
        keys, inverse = np.unique(np.array(profiles, dtype=np.int64).reshape(-1, 5),
                                  axis=0, return_inverse=True)
        assert int(keys.max())*3*Q < 2**52
        dtype = np.uint16 if len(keys) <= 2**16 else np.uint32
        groups[k] = (keys[:, 1:].astype(np.float64), keys[:, 0].astype(np.float64),
                     inverse.reshape(-1, N).astype(dtype))
    slab_keys = [(SLAB, (SLAB+2*Q)*denominator, (2*Q+1)*denominator, 1),
                 (SLAB, 2*Q*denominator, denominator, 0)]
    slab_indices = np.array([0]*SLAB+[1]*(N-SLAB), dtype=np.int64).reshape(1, N)
    return groups, (slab_keys, slab_indices), denominator, eligible_count


def check_interval(groups, reference, denominator, lo, hi, q=Q):
    total, slab = q**3, q*q
    mid = (lo+hi)//2
    a, b = mid-lo, hi-mid
    b0, b1, bd = basis((mid, mid), 3, q), basis((lo, hi), 3, q), basis((lo, hi), 2, q)
    keys, indices = reference
    prior = ratio(slab, total)
    log_prior = log_range(prior)
    terms = [term_enclosures(t, b0, b1, bd, denominator, prior, log_prior, q) for t in keys]
    weights = np.bincount(indices.ravel()).tolist()
    ref_center = sum(v[0][0]*w for v, w in zip(terms, weights))*SCALE
    ref_start = (ref_center-a*sum(v[1][1]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
    ref_end = (ref_center+b*sum(v[1][0]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
    v0, v1, vd = ([binary64(box) for box in boxes] for boxes in (b0, b1, bd))
    left_radius, right_radius = binary64((a, a)), binary64((b, b))
    by_size = [0]*(total+1)
    for k, (coefficients, denominators, indices) in groups.items():
        center, slo, shi = vector_enclosures(coefficients, k, v0, v1, vd, denominators, q)
        upper_left = upper(center+upper(-slo*np.where(slo < 0, left_radius[1], left_radius[0])))
        upper_right = upper(center+upper(shi*np.where(shi < 0, right_radius[0], right_radius[1])))
        by_size[k] = min(k*ref_start-slab*sum_upper(upper_left, indices),
                         k*ref_end-slab*sum_upper(upper_right, indices))
    return by_size


def verify_middle(patterns, groups, reference, denominator):
    pending = [(SCALE >> 14, SCALE-(SCALE >> 17), 0)]
    accepted = []
    checked = 0
    start = perf_counter()
    while pending:
        lo, hi, depth = pending.pop()
        by_size = check_interval(groups, reference, denominator, lo, hi)
        shift = max(0, max(map(abs, by_size)).bit_length()+Q.bit_length()-62)
        lookup = np.array([v >> shift for v in by_size], dtype=np.int64)
        bound = int(lookup[patterns].sum(axis=1, dtype=np.int64).min()) << shift
        checked += 1
        if checked % 15 == 0 or checked == 1:
            print(f'{checked} nodes, {len(accepted)} accepted, depth {depth}, '
                  f'{perf_counter()-start:.1f}s.', flush=True)
        if bound > 0:
            accepted.append((depth, bound))
        else:
            mid = (lo+hi)//2
            assert depth < 45 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return len(accepted), max(d for d, _ in accepted), Fraction(min(v for _, v in accepted), SLAB*N*SUM_SCALE)


if __name__ == '__main__':
    # The high-noise cutoff comes from the known general endpoint theorem.
    assert Fraction(1, 2**14) < Fraction(1, N*(Q-1)*(3+Q-1))
    assert Fraction(146, 10*2**17) < Fraction(Q, N*N)
    patterns = candidate_patterns()
    sizes = set(patterns.ravel().tolist())-{SLAB}
    assert sizes == set(range(9, 72))-{SLAB}
    groups, reference, denominator, slices = prepare(sizes)
    profiles = sum(len(indices) for _, _, indices in groups.values())
    assert slices == 487369
    assert profiles == 1328
    print(f'{len(patterns):,} patterns, {slices:,} slice-size vectors, '
          f'{profiles:,} coefficient profiles, '
          f'{sum(len(keys) for keys, _, _ in groups.values()):,} coefficient terms, '
          f'denominator {denominator}.', flush=True)
    print(verify_middle(patterns, groups, reference, denominator), flush=True)
