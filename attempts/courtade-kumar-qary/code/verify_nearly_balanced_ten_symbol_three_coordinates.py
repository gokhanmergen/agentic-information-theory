"""Verify the ten-symbol comparison for fiber sizes 95 through 105."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

import numpy as np

from verify_balanced_ten_symbol_three_coordinates import Q, SLAB, PREFIX_SCALE, slice_tables
from verify_ternary import ONE, SCALE, log_range, ratio, scale
from verify_unrestricted_eight_symbol_three_coordinates import coefficient_profiles, minimum_pattern_gap
from verify_unrestricted_quinary_three_coordinates import SUM_SCALE
from verify_unrestricted_six_symbol_three_coordinates import check_interval


N = Q**3
SIZES = tuple(range(95, 106))


def one_largest(task):
    size, largest = task
    return size, coefficient_profiles(
        size, *slice_tables(), q=Q, largest_slice=largest, prefix_scale=PREFIX_SCALE
    )


def combine(groups):
    combined_keys = []
    combined_indices = []
    offset = 0
    for coefficients, denominators, indices in groups:
        combined_keys.append(np.column_stack((denominators, coefficients)))
        combined_indices.append(indices.astype(np.int64)+offset)
        offset += len(denominators)
    keys, inverse = np.unique(np.concatenate(combined_keys), axis=0, return_inverse=True)
    dtype = np.uint16 if len(keys) <= 2**16 else np.uint32
    return keys[:,1:].copy(), keys[:,0].copy(), inverse[np.vstack(combined_indices)].astype(dtype)


def prepare(sizes):
    unequal = [size for size in sizes if size != SLAB]
    tasks = [(size, largest) for size in unequal
             for largest in range((size+Q-1)//Q, min(size,SLAB)+1)]
    groups = {size: [] for size in unequal}
    eligible = 0
    with ProcessPoolExecutor(max_workers=6) as pool:
        for size, (arrays, count) in pool.map(one_largest, tasks):
            if count:
                groups[size].append(arrays)
                eligible += count
    return {size: combine(rows) for size, rows in groups.items()}, eligible


def verify(sizes, groups):
    keys=[(SLAB,SLAB+2*Q,2*Q+1,1),(SLAB,2*Q,1,0)]
    reference = keys, np.array([0]*SLAB+[1]*(N-SLAB), dtype=np.int64).reshape(1,N)
    pending = [(SCALE>>17,SCALE-(SCALE>>21),0)]
    accepted = []
    while pending:
        lo,hi,depth = pending.pop()
        values = check_interval(groups,reference,1,lo,hi,Q)
        gap=minimum_pattern_gap(values,sizes,Q)
        if gap>0:
            accepted.append((depth,gap))
            continue
        mid=(lo+hi)//2
        assert depth<45 and lo<mid<hi, (float(Fraction(mid,SCALE)),gap)
        pending.extend(((mid,hi,depth+1),(lo,mid,depth+1)))
    return (len(accepted),max(d for d,_ in accepted),
            Fraction(min(gap for _,gap in accepted),SLAB*N*SUM_SCALE))


if __name__=="__main__":
    assert Fraction(1,2**17) < Fraction(1,N*(Q-1)*(Q+2))
    assert Fraction(18,2**21) < Fraction(Q,N*N)
    assert log_range(scale(ONE,2))[1] < ratio(7,10)[0]
    assert log_range(scale(ONE,9))[1] < ratio(23,10)[0]
    groups, eligible = prepare(SIZES)
    profiles = sum(len(arrays[2]) for arrays in groups.values())
    assert eligible == 60_800_061 and profiles == 852
    print(f"{eligible:,} eligible tuples and {profiles:,} profiles.", flush=True)
    print(verify(SIZES, groups), flush=True)
