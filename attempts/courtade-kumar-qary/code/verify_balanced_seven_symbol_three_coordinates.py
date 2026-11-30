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
SIZE = Q**2
N = Q**3
HIGH_EXPONENT = 12
LOW_EXPONENT = 16


def profiles():
    slab_sizes = (0,)*(Q-1)+(SIZE,)
    counts, membership, feasible, denominator = pair_majorants(Q)
    sizes = np.array([s for s in partitions(SIZE, Q, maximum=SIZE) if s != slab_sizes],
                     dtype=np.int64)
    limits = extent_bounds(sizes, Q)
    valid = feasible[sizes, limits].all(axis=1)
    sizes, limits = sizes[valid], limits[valid]
    assert len(sizes) == 14557
    profiles = []
    for first, second in grouped_slopes(SIZE, Q, sizes, limits, counts, membership, denominator):
        profiles.append([(x/denominator,y/denominator,int(i < SIZE))
                         for i,(x,y) in enumerate(zip(first, second))])
    assert len(profiles) == 38
    return profiles


def check_endpoints(profiles):
    variance = max(sum((Q*x/SIZE-3)**2 for x, _, _ in row)/N for row in profiles)
    assert Q-1-variance == Fraction(640, 2401)
    high = Fraction(1, 2**HIGH_EXPONENT)
    excess = high*(39+27*high)
    assert 6*(1-3*high) > (1+6*high)*(variance+5*excess+excess**2)

    alpha = Fraction(1, 2**LOW_EXPONENT)
    rho = 1-Q*alpha/(Q-1)
    assert 3*Q*alpha/(Q-1) < Fraction(1, 4)
    assert log_range(scale(ONE, 4))[0] > SCALE
    log_two = Fraction(log_range(scale(ONE, 2))[0], SCALE)
    log_errors = Fraction(log_range(scale(ONE, Q-1))[1], SCALE)
    first_order = []
    upper_logs = {}
    for row in profiles:
        assert all(0 <= x <= 3*Q**2 and 0 <= y <= 3*Q for x, y, _ in row)
        weights = [y/(Q-1) for _, y, z in row if z == 0 and y]
        flux = sum(weights)/SIZE
        first_order.append(flux)
        for weight in set(weights)-upper_logs.keys():
            enclosure = ratio(weight.numerator, weight.denominator)
            upper_logs[weight] = mul(enclosure, log_range(enclosure))[1]
        log_sum = Fraction(sum(upper_logs[weight] for weight in weights), SCALE*SIZE)
        assert rho**2*flux > 1
        gain = (rho**2*flux-1)*LOW_EXPONENT*log_two+rho**5*flux-max(log_sum, rho**2*log_sum)
        assert gain > 1+log_errors
    assert min(first_order) == Fraction(22, 21)


def prepare(profiles):
    packed = []
    for row in profiles:
        group = []
        for x, y, z in row:
            denominator = lcm(x.denominator, y.denominator)
            group.append((denominator, SIZE*denominator, int(x*denominator),
                          int(y*denominator), z*denominator))
        packed.append(group)
    keys, inverse = np.unique(np.array(packed, dtype=np.int64).reshape(-1, 5),
                              axis=0, return_inverse=True)
    assert int(keys.max())*3*Q < 2**52 and len(keys) < 2**16
    return (keys[:, 1:].astype(np.float64), keys[:, 0].astype(np.float64),
            inverse.reshape(-1, N).astype(np.uint16))


def verify_middle(keys, denom, indices):
    prior = ratio(SIZE, N)
    log_prior = log_range(prior)
    slab = ((SIZE, SIZE+2*Q, 2*Q+1, 1), (SIZE, 2*Q, 1, 0))
    counts = (SIZE, N-SIZE)
    pending = [(SCALE >> HIGH_EXPONENT, SCALE-(SCALE >> LOW_EXPONENT), 0)]
    accepted = []
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        left_radius, right_radius = mid-lo, hi-mid
        b0 = basis((mid, mid), 3, Q)
        b1 = basis((lo, hi), 3, Q)
        bd = basis((lo, hi), 2, Q)
        terms = [term_enclosures(term, b0, b1, bd, 1, prior, log_prior, Q) for term in slab]
        ref_center = sum(v[0][0]*k for v, k in zip(terms, counts))*SCALE
        ref_left = ref_center-left_radius*sum(v[1][1]*k for v, k in zip(terms, counts))
        ref_right = ref_center+right_radius*sum(v[1][0]*k for v, k in zip(terms, counts))
        start = ref_left*SUM_SCALE//SCALE**2
        end = ref_right*SUM_SCALE//SCALE**2
        v0, v1, vd = ([binary64(box) for box in boxes] for boxes in (b0, b1, bd))
        l_lo, l_hi = binary64((left_radius, left_radius))
        r_lo, r_hi = binary64((right_radius, right_radius))
        center, slope_lo, slope_hi = vector_enclosures(keys, SIZE, v0, v1, vd, denom, Q)
        left = upper(center+upper(-slope_lo*np.where(slope_lo < 0, l_hi, l_lo)))
        right = upper(center+upper(slope_hi*np.where(slope_hi < 0, r_lo, r_hi)))
        gap = min(start-sum_upper(left, indices), end-sum_upper(right, indices))
        if gap > 0:
            accepted.append((depth, gap))
        else:
            assert depth < 55 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return (len(accepted), max(d for d, _ in accepted),
            Fraction(min(g for _, g in accepted), N*SUM_SCALE))


if __name__ == '__main__':
    groups = profiles()
    check_endpoints(groups)
    print(f'{len(groups)} coefficient profiles passed the endpoint checks.', flush=True)
    print(verify_middle(*prepare(groups)), flush=True)
