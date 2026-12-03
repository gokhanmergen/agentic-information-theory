"""Continue the unrestricted nine-symbol three-coordinate comparison."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from time import perf_counter

import numpy as np

from verify_nine_symbol_flat_pair import candidate_sizes
from verify_small_output_contraction import phi, verify_capacity_ratio
from verify_ternary import ONE, SCALE, add, divide, log_range, mul, ratio, scale, sub
from verify_unrestricted_eight_symbol_three_coordinates import coefficient_profiles, minimum_pattern_gap
from verify_unrestricted_quinary_three_coordinates import SUM_SCALE, pair_majorants
from verify_unrestricted_six_symbol_three_coordinates import check_interval


Q = 9
SLAB = Q**2
N = Q**3
LARGEST_ENUMERATED = 99
CAPACITY_CEILINGS = (2090, 2072, 2058, 2044, 2032, 2020, 2010, 2002, 1994, 1986, 1980, 1974, 1970, 1966, 1965, 1965, 1965, 1965, 1965, 1965, 1965, 1968, 1972, 1978, 1984, 1994, 2006, 2018, 2036, 2056, 2084, 2122)


@cache
def slice_tables():
    tables = pair_majorants(Q)
    assert 3*Q**2*(N-1)*tables[-1] < 2**63
    return tables


def profiles_for_size(size):
    return coefficient_profiles(size, *slice_tables(), q=Q)


def prepare(sizes):
    enumerated = tuple(k for k in sizes if k <= LARGEST_ENUMERATED and k != SLAB)
    groups = {}
    eligible = 0
    with ProcessPoolExecutor(max_workers=6) as pool:
        for size, (profiles, count) in zip(enumerated, pool.map(profiles_for_size, enumerated)):
            groups[size] = profiles
            eligible += count
    return groups, eligible


def check_capacity_windows():
    rectangles = 0
    for index, ceiling in enumerate(CAPACITY_CEILINGS):
        window = (index*SCALE//32, (index+1)*SCALE//32)
        count, _ = verify_capacity_ratio(Q, ratio(ceiling, 1000), window)
        rectangles += count
    print(f"{rectangles:,} scalar capacity rectangles passed.", flush=True)


def capacity(point):
    left = (SCALE+(Q-1)*point,)*2
    right = (SCALE-point,)*2
    return divide(add(phi(left), scale(phi(right), Q-1)), Q)


@cache
def log_entropy(k):
    return log_range(ratio(N,k))


@cache
def boundary_flux(k):
    # Lindsey's lexicographic edge-isoperimetry for products of complete graphs.
    internal = sum(i//SLAB + (i//Q)%Q + i%Q for i in range(k))
    return ratio(3*(Q-1)*k-2*internal, k*(Q-1))


def boundary_loss(lo, hi):
    alpha = divide(scale((SCALE-hi,SCALE-lo),Q-1),Q)
    if 3*alpha[1] > SCALE:
        return (0,0)
    lower_stay = sub(ONE,(alpha[1],)*2)
    same_two = mul(lower_stay,lower_stay)
    same_three = mul(same_two,lower_stay)
    log_exit = scale(log_range((3*alpha[1],)*2),-1)
    return mul((alpha[0],)*2,mul(same_two,add(log_exit,same_three)))


def entropy_factor(lo, hi):
    first = min(31, 32*lo//SCALE)
    last = min(31, 32*hi//SCALE)
    c = min(CAPACITY_CEILINGS[first:last+1])
    upper_ratio = (Fraction(1000,c)+2*Fraction(10000,21972))/3
    return ratio(upper_ratio.numerator,upper_ratio.denominator)


def interval_gaps(groups, reference, sizes, lo, hi):
    gaps = check_interval(groups, reference, 1, lo, hi, Q)
    cap_lo, cap_hi = max(0,capacity(lo)[0]), capacity(hi)[1]
    alpha_loss = boundary_loss(lo,hi)
    contraction = entropy_factor(lo,hi)
    for k in sizes:
        entropy = log_entropy(k)
        normalized = sub(ONE,mul(contraction,entropy))[0]
        capacity_bound = cap_lo if normalized >= 0 else cap_hi
        flat_gap = k*SLAB*SUM_SCALE*normalized*capacity_bound//SCALE**2
        entropy_gap = k*SLAB*SUM_SCALE*(cap_lo-entropy[1]+mul(alpha_loss,boundary_flux(k))[0])//SCALE
        bound = max(flat_gap,entropy_gap)
        if k in groups or k==SLAB:
            gaps[k] = max(gaps[k],bound)
        else:
            gaps[k] = bound
    return gaps


def reference_profile():
    coefficients = [(SLAB, SLAB+2*Q, 2*Q+1, 1), (SLAB, 2*Q, 1, 0)]
    profile = np.array([0]*SLAB+[1]*(N-SLAB), dtype=np.int64).reshape(1, N)
    return coefficients, profile


def verify_middle(sizes, groups):
    reference = reference_profile()
    pending = [(SCALE >> 16, SCALE-(SCALE >> 20), 0)]
    accepted = []
    checked = 0
    started = perf_counter()
    while pending:
        lo, hi, depth = pending.pop()
        bound = minimum_pattern_gap(interval_gaps(groups,reference,sizes,lo,hi),sizes,Q)
        checked += 1
        if checked == 1 or checked % 15 == 0:
            print(f"{checked} nodes, {len(accepted)} accepted, depth {depth}, "
                  f"{perf_counter()-started:.1f}s.",flush=True)
        if bound > 0:
            accepted.append((depth,bound))
        else:
            mid = (lo+hi)//2
            assert depth<45 and lo<mid<hi,(float(Fraction(mid,SCALE)),bound)
            pending.extend(((mid,hi,depth+1),(lo,mid,depth+1)))
    return (len(accepted), max(depth for depth,_ in accepted),
            Fraction(min(bound for _,bound in accepted),SLAB*N*SUM_SCALE))


if __name__ == '__main__':
    assert Fraction(1, 2**16) < Fraction(1, N*(Q-1)*(3+Q-1))
    assert Fraction(171, 10*2**20) < Fraction(Q, N*N)
    assert log_range(scale(ONE, 2))[1] < ratio(7, 10)[0]
    assert log_range(scale(ONE, 8))[1] < ratio(21, 10)[0]
    assert log_range(scale(ONE, Q))[0] > ratio(21972, 10000)[1]
    sizes = candidate_sizes()
    assert sizes == tuple(range(7, 189))
    check_capacity_windows()
    groups, count = prepare(sizes)
    assert count == 39_411_466
    print(f"{count:,} eligible tuples, {sum(len(v[2]) for v in groups.values()):,} profiles, "
          f"{sum(len(v[0]) for v in groups.values()):,} terms.", flush=True)
    print(verify_middle(sizes, groups), flush=True)
