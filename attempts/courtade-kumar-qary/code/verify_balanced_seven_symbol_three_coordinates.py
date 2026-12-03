"""Verify balanced seven-symbol quantizers using grouped slice profiles."""
from fractions import Fraction
from math import lcm

import numpy as np

from verify_ternary import ONE, SCALE, log_range, mul, ratio, scale
from verify_unrestricted_quinary_three_coordinates import (
    SUM_SCALE, basis, binary64, extent_bounds, pair_majorants, sum_upper,
    term_enclosures, upper, vector_enclosures,
)
from verify_unrestricted_six_symbol_three_coordinates import grouped_slopes, partitions


Q = 7
HIGH_EXPONENT = 12
LOW_EXPONENT = 16


def profiles(q=Q, expected_tuples=14557, expected_groups=38):
    size = q*q
    slab_sizes = (0,)*(q-1)+(size,)
    counts, membership, feasible, denominator = pair_majorants(q)
    sizes = np.array([s for s in partitions(size, q, maximum=size) if s != slab_sizes],
                     dtype=np.int64)
    limits = extent_bounds(sizes, q)
    valid = feasible[sizes, limits].all(axis=1)
    sizes, limits = sizes[valid], limits[valid]
    assert len(sizes) == expected_tuples
    profiles = []
    for first, second in grouped_slopes(size, q, sizes, limits, counts, membership, denominator):
        profiles.append([(x/denominator,y/denominator,int(i < size))
                         for i,(x,y) in enumerate(zip(first, second))])
    assert len(profiles) == expected_groups
    return profiles


def check_endpoints(profiles, q=Q, variance_gap=Fraction(640, 2401),
                    flux_floor=Fraction(22, 21), root_bound=Fraction(5, 2),
                    low_exponent=LOW_EXPONENT):
    size, total = q*q, q**3
    variance = max(sum((q*x/size-3)**2 for x, _, _ in row)/total for row in profiles)
    assert q-1-variance == variance_gap
    assert root_bound**2 > q-1
    high = Fraction(1, 2**HIGH_EXPONENT)
    excess = high*((6*q-3)+(4*q-1)*high)
    assert (q-1)*(1-3*high) > (1+(q-1)*high)*(variance+2*root_bound*excess+excess**2)

    alpha = Fraction(1, 2**low_exponent)
    rho = 1-q*alpha/(q-1)
    assert 3*q*alpha/(q-1) < Fraction(1, 4)
    assert log_range(scale(ONE, 4))[0] > SCALE
    log_two = Fraction(log_range(scale(ONE, 2))[0], SCALE)
    log_errors = Fraction(log_range(scale(ONE, q-1))[1], SCALE)
    first_order = []
    upper_logs = {}
    for row in profiles:
        assert all(0 <= x <= 3*q**2 and 0 <= y <= 3*q for x, y, _ in row)
        weights = [y/(q-1) for _, y, z in row if z == 0 and y]
        flux = sum(weights)/size
        first_order.append(flux)
        for weight in set(weights)-upper_logs.keys():
            enclosure = ratio(weight.numerator, weight.denominator)
            upper_logs[weight] = mul(enclosure, log_range(enclosure))[1]
        log_sum = Fraction(sum(upper_logs[weight] for weight in weights), SCALE*size)
        assert rho**2*flux > 1
        gain = (rho**2*flux-1)*low_exponent*log_two+rho**5*flux-max(log_sum, rho**2*log_sum)
        assert gain > 1+log_errors
    assert min(first_order) == flux_floor


def prepare(profiles, q=Q):
    packed = []
    for row in profiles:
        group = []
        for x, y, z in row:
            denominator = lcm(x.denominator, y.denominator)
            group.append((denominator, q*q*denominator, int(x*denominator),
                          int(y*denominator), z*denominator))
        packed.append(group)
    keys, inverse = np.unique(np.array(packed, dtype=np.int64).reshape(-1, 5),
                              axis=0, return_inverse=True)
    assert int(keys.max())*3*q < 2**52 and len(keys) < 2**16
    return (keys[:, 1:].astype(np.float64), keys[:, 0].astype(np.float64),
            inverse.reshape(-1, q**3).astype(np.uint16))


def verify_middle(keys, denom, indices, q=Q, low_exponent=LOW_EXPONENT):
    size, total = q*q, q**3
    prior = ratio(size, total)
    log_prior = log_range(prior)
    slab = ((size, size+2*q, 2*q+1, 1), (size, 2*q, 1, 0))
    counts = (size, total-size)
    pending = [(SCALE >> HIGH_EXPONENT, SCALE-(SCALE >> low_exponent), 0)]
    accepted = []
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        left_radius, right_radius = mid-lo, hi-mid
        b0 = basis((mid, mid), 3, q)
        b1 = basis((lo, hi), 3, q)
        bd = basis((lo, hi), 2, q)
        terms = [term_enclosures(term, b0, b1, bd, 1, prior, log_prior, q) for term in slab]
        ref_center = sum(v[0][0]*k for v, k in zip(terms, counts))*SCALE
        ref_left = ref_center-left_radius*sum(v[1][1]*k for v, k in zip(terms, counts))
        ref_right = ref_center+right_radius*sum(v[1][0]*k for v, k in zip(terms, counts))
        start = ref_left*SUM_SCALE//SCALE**2
        end = ref_right*SUM_SCALE//SCALE**2
        v0, v1, vd = ([binary64(box) for box in boxes] for boxes in (b0, b1, bd))
        l_lo, l_hi = binary64((left_radius, left_radius))
        r_lo, r_hi = binary64((right_radius, right_radius))
        center, slope_lo, slope_hi = vector_enclosures(keys, size, v0, v1, vd, denom, q)
        left = upper(center+upper(-slope_lo*np.where(slope_lo < 0, l_hi, l_lo)))
        right = upper(center+upper(slope_hi*np.where(slope_hi < 0, r_lo, r_hi)))
        gap = min(start-sum_upper(left, indices), end-sum_upper(right, indices))
        if gap > 0:
            accepted.append((depth, gap))
        else:
            assert depth < 55 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return (len(accepted), max(d for d, _ in accepted),
            Fraction(min(g for _, g in accepted), total*SUM_SCALE))


if __name__ == '__main__':
    groups = profiles()
    check_endpoints(groups)
    print(f'{len(groups)} coefficient profiles passed the endpoint checks.', flush=True)
    print(verify_middle(*prepare(groups)), flush=True)
