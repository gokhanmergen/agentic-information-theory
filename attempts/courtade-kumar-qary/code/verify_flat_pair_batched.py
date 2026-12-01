"""Batch exact affine interval certificates for two-coordinate flat fibers."""
from collections import defaultdict
from fractions import Fraction
from time import perf_counter

import numpy as np

from verify_quinary_flat_pair import loss_and_slope
from verify_small_output_contraction import ONE, SCALE, log_range, scale


PRECISION = 1 << 100
WORD = 1 << 55
ROUNDING = SCALE*SCALE//PRECISION


def prepare_shapes(profiles, q):
    grouped = defaultdict(list)
    log_q = log_range(scale(ONE,q))
    for profile, log_size in profiles:
        k = next(iter(profile))[0]
        grouped[k].append((profile,log_size))
    blocks = []
    for k, rows in sorted(grouped.items()):
        terms = sorted({term for row,_ in rows for term in row})
        counts = np.array([[row.get(term,0) for term in terms] for row,_ in rows],
                          dtype=np.int64)
        entropy = rows[0][1]
        assert all(log_size==entropy for _,log_size in rows)
        assert np.all(counts.sum(axis=1)==q*q)
        blocks.append((terms, counts, Fraction(entropy[0],log_q[1])))
    return blocks


def affine_bounds(center, slope, lo_delta, hi_delta, index):
    if index == 0:
        return (SCALE*center[0] - lo_delta*slope[1],
                SCALE*center[0],
                SCALE*center[0] + hi_delta*slope[0])
    return (SCALE*center[1] - lo_delta*slope[0],
            SCALE*center[1],
            SCALE*center[1] + hi_delta*slope[1])


def compare(terms, counts, log_ratio, values, references, q):
    weighted = [[-(-edge//ROUNDING) for edge in values[term]] for term in terms]
    pairs = [[divmod(edge,WORD) for edge in row] for row in weighted]
    assert max(abs(hi) for row in pairs for hi,_ in row)*q*q < 2**62
    integer = np.array(pairs,dtype=np.int64)
    upper_high = counts @ integer[:,:,0].copy()
    upper_low = counts @ integer[:,:,1].copy()
    upper_high += upper_low >> 55
    upper_low %= WORD
    targets = [divmod(reference*log_ratio.numerator//(ROUNDING*log_ratio.denominator), WORD)
               for reference in references]
    for j, (hi, lo) in enumerate(targets):
        assert abs(hi) < 2**62
        failed = (upper_high[:,j]>hi) | ((upper_high[:,j]==hi) & (upper_low[:,j]>=lo))
        if failed.any():
            return False
    return True


def check_middle_batch(profiles, q, high, low, report=False):
    assert q*q*(WORD-1) < 2**62
    assert ROUNDING*PRECISION == SCALE*SCALE
    blocks = prepare_shapes(profiles,q)
    slab = {(q,q+1,1):q,(q,1,0):q*q-q}
    terms = set(slab) | {t for row,_,_ in blocks for t in row}
    pending = [(SCALE >> high, SCALE-(SCALE >> low), 0)]
    accepted = []
    checked = 0
    started = perf_counter()
    while pending:
        lo,hi,depth = pending.pop()
        mid=(lo+hi)//2
        affine={t:loss_and_slope(*t,mid,(lo,hi),q) for t in terms}
        references=[0,0,0]
        for term, multiplicity in slab.items():
            bounds=affine_bounds(*affine[term],mid-lo,hi-mid,0)
            for j, bound in enumerate(bounds):
                references[j] += multiplicity*bound
        values={term:affine_bounds(*affine[term],mid-lo,hi-mid,1) for term in terms}
        if all(compare(t,c,r,values,references,q) for t,c,r in blocks):
            accepted.append(depth)
        else:
            assert depth < 100 and lo < mid < hi
            pending.extend(((mid,hi,depth+1),(lo,mid,depth+1)))
        checked += 1
        if report and checked%50==0:
            print(f"{checked} nodes, {len(accepted)} accepted, depth {depth}, "
                  f"{perf_counter()-started:.1f}s.",flush=True)
    return len(accepted),max(accepted)
