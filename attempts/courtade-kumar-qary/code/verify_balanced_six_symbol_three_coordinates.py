"""Certify the balanced six-symbol case using constrained slice posteriors."""
from fractions import Fraction

import numpy as np

from verify_ternary import SCALE, log_range, ratio
from verify_unrestricted_quinary_three_coordinates import (
    SUM_SCALE, basis, binary64, extent_bounds, pair_majorants, sum_upper,
    term_enclosures, upper, vector_enclosures,
)


Q = 6
N = Q**3
SIZE = Q**2
HIGH_EXPONENT = 12
LOW_EXPONENT = 36


def prepare():
    counts, membership, feasible, denominator = pair_majorants(Q)
    def partitions(total, slots, minimum):
        if slots == 1:
            if minimum <= total <= SIZE:
                yield (total,)
            return
        for first in range(minimum, total//slots+1):
            for tail in partitions(total-first, slots-1, first):
                yield (first, *tail)
    sizes = np.array([s for s in partitions(SIZE, Q, 0) if s != (0,)*(Q-1)+(SIZE,)],
                     dtype=np.int64)
    sides = extent_bounds(sizes, Q)
    allowable = feasible[sizes, sides].all(axis=1)
    sizes, sides = sizes[allowable], sides[allowable]
    d, z = counts[sizes, sides], membership[sizes]
    c1 = d.sum(axis=1, keepdims=True)+denominator*sizes[:, :, None]
    c2 = d+denominator*z.sum(axis=1, keepdims=True)
    assert len(sizes) == 2100
    assert c1.max() <= 3*Q**2*denominator
    assert c2.max() <= 3*Q*denominator
    centered = Q*c1-3*SIZE*denominator
    assert int(np.max(abs(centered))).bit_length()*2+N.bit_length() < 63
    maximum = int((centered**2).sum(axis=(1, 2)).max())
    assert 5-Fraction(maximum, N*(SIZE*denominator)**2) == Fraction(49, 162)
    outside = z == 0
    edge_minimum = int((c2*outside).sum(axis=(1, 2)).min())
    assert Fraction(edge_minimum, SIZE*(Q-1)*denominator) == Fraction(11, 10)
    assert int(c2[outside].max()) == 10*denominator
    keys, inverse = np.unique(np.stack((c1, c2, z*denominator), axis=-1).reshape(-1, 3),
                              axis=0, return_inverse=True)
    indices = inverse.reshape(-1, N)
    assert len(keys) < 2**16
    coeffs = np.column_stack((np.full(len(keys), SIZE*denominator), keys)).astype(np.float64)
    return coeffs, indices.astype(np.uint16), denominator


def check_analytic():
    h = Fraction(1, 2**HIGH_EXPONENT)
    excess = h*(33+23*h)
    var = Fraction(19, 4)+Fraction(9, 2)*excess+excess**2
    assert 5*(1-3*h) > (1+5*h)*var
    a = Fraction(1, 2**LOW_EXPONENT)
    retention = 1-Fraction(6, 5)*a
    assert 2+Fraction(108, 25)*a+Fraction(36, 125)*a*a < Fraction(201, 100)
    assert retention**3 > Fraction(999, 1000)
    assert Fraction(11, 10)*retention**2 > Fraction(1099, 1000)
    assert log_range(ratio(201, 100))[1] < ratio(7, 10)[0]
    assert log_range(ratio(5, 1))[1] < ratio(17, 10)[0]
    assert log_range(ratio(2, 1))[0] > ratio(11, 16)[1]
    assert (Fraction(99, 1000)*LOW_EXPONENT*Fraction(11, 16)
            + Fraction(1099, 1000)*Fraction(299, 1000)) > Fraction(27, 10)


def verify_middle(coeffs, indices, denominator):
    prior = ratio(SIZE, N)
    log_prior = log_range(prior)
    reference = ((SIZE, (SIZE+2*Q)*denominator, (2*Q+1)*denominator, 1),
                 (SIZE, 2*Q*denominator, denominator, 0))
    weights = (SIZE, N-SIZE)
    pending = [(SCALE >> HIGH_EXPONENT, SCALE-(SCALE >> LOW_EXPONENT), 0)]
    accepted = []
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        a, b = mid-lo, hi-mid
        b0 = basis((mid, mid), 3, Q)
        b1 = basis((lo, hi), 3, Q)
        bd = basis((lo, hi), 2, Q)
        terms = [term_enclosures(t, b0, b1, bd, denominator, prior, log_prior, Q)
                 for t in reference]
        ref_center = sum(v[0][0]*w for v, w in zip(terms, weights))*SCALE
        start = (ref_center-a*sum(v[1][1]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
        end = (ref_center+b*sum(v[1][0]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
        v0, v1, vd = ([binary64(box) for box in boxes] for boxes in (b0, b1, bd))
        l_lo, l_hi = binary64((a, a))
        r_lo, r_hi = binary64((b, b))
        center, slope_lo, slope_hi = vector_enclosures(coeffs, SIZE, v0, v1, vd, denominator, Q)
        left = upper(center+upper(-slope_lo*np.where(slope_lo < 0, l_hi, l_lo)))
        right = upper(center+upper(slope_hi*np.where(slope_hi < 0, r_lo, r_hi)))
        gap = min(start-sum_upper(left, indices), end-sum_upper(right, indices))
        if gap > 0:
            accepted.append((depth, gap))
        else:
            assert depth < 75 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return len(accepted), max(d for d, _ in accepted), Fraction(min(g for _, g in accepted), N*SUM_SCALE)


if __name__ == '__main__':
    check_analytic()
    coefficients, indices, denominator = prepare()
    print(f'{len(indices):,} slice vectors, {len(coefficients):,} coefficients, '
          f'denominator {denominator}. Endpoints checked.', flush=True)
    print(verify_middle(coefficients, indices, denominator), flush=True)
