"""Exact unbalanced ternary Courtade–Kumar certificate in four coordinates."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb
from time import perf_counter

import numpy as np

from verify_ternary import BITS, ONE, SCALE, add, divide, logarithm_series, mul, ratio, scale, sub
from verify_ternary_three_coordinates import height_matrices


Q = 3
N = 81
WORDS = tuple(product(range(Q), repeat=3))
MATCHES = np.array([[sum(a == b for a, b in zip(x, y)) for x in WORDS] for y in WORDS])
BINOM = np.array([[comb(m, j) for j in range(4)] for m in range(4)], dtype=np.int32)


def slice_tables():
    membership = np.array([[z < heights[Q*x+y] for x, y, z in WORDS]
                           for heights in height_matrices(Q)], dtype=np.int32)
    masks = [sum(1 << i for i, bit in enumerate(row) if bit) for row in membership]
    size = membership.sum(axis=1, dtype=np.int32)
    marginals = np.empty((len(masks), 3), dtype=np.int32)
    weights = np.array([1024, 32, 1], dtype=np.int32)
    for i in range(3):
        coordinate = np.array([word[i] for word in WORDS])
        selector = (coordinate[:, None] == np.arange(Q)[None, :]).astype(np.int32)
        marginals[:, i] = membership @ selector @ weights
    stats = np.stack([membership @ BINOM[MATCHES, j].T for j in range(4)], axis=-1)
    return masks, size, marginals, stats


def enumerate_profiles():
    masks, sizes, marginals, stats = slice_tables()
    edges = defaultdict(list)
    visited = 0
    retained = 0
    for mid, mask in enumerate(masks):
        top = np.array([i for i, candidate in enumerate(masks) if not mask & ~candidate])
        bottom = np.array([i for i, candidate in enumerate(masks) if not candidate & ~mask])
        visited += len(top) * len(bottom)
        a = np.repeat(top, len(bottom))
        c = np.tile(bottom, len(top))
        signatures = marginals[a] + marginals[mid] + marginals[c]
        axis_zero = sizes[a]*1024 + sizes[mid]*32 + sizes[c]
        ordered = ((axis_zero >= signatures[:, 0]) & (signatures[:, 0] >= signatures[:, 1])
                   & (signatures[:, 1] >= signatures[:, 2]))
        a, c = a[ordered], c[ordered]
        retained += len(a)
        k = sizes[a] + sizes[mid] + sizes[c]
        base = stats[a] + stats[mid] + stats[c]
        rows = []
        for layer in (stats[a], np.broadcast_to(stats[mid], base.shape), stats[c]):
            c1 = base[:, :, 1] + layer[:, :, 0]
            c2 = base[:, :, 2] + layer[:, :, 1]
            c3 = base[:, :, 3] + layer[:, :, 2]
            c4 = layer[:, :, 3]
            rows.append((c1 << 11) | (c2 << 5) | (c3 << 1) | c4)
        packed = np.sort(np.concatenate(rows, axis=1), axis=1)
        for size in np.unique(k):
            edges[int(size)].append(packed[k == size])
    assert visited == 17792748
    print(f'{visited:,} downsets including empty, {retained:,} after marginal-order symmetry.', flush=True)
    return {k: np.unique(np.concatenate(chunks), axis=0) for k, chunks in edges.items()}


MASK=SCALE-1
TABLE_BITS=8
TABLE_SIZE=1<<TABLE_BITS
REMAINDER_TERMS=7
ANCHORS=tuple(logarithm_series(ratio(i,2*TABLE_SIZE+i)) for i in range(TABLE_SIZE))
LOG_TWO=logarithm_series(ratio(1,3))
DENOMINATOR=2*TABLE_SIZE+1
assert 2*SCALE*DENOMINATOR**2 <= ((2*REMAINDER_TERMS+1) *
        (DENOMINATOR**2-1)*DENOMINATOR**(2*REMAINDER_TERMS+1))

def residual_series(box):
    l,u=box
    ls=l*l>>BITS
    us=(u*u+MASK)>>BITS
    a=b=0
    for j in range(REMAINDER_TERMS):
        d=2*j+1
        a+=l//d
        b+=(u+d-1)//d
        l=l*ls>>BITS
        u=(u*us+MASK)>>BITS
    return 2*a,2*b+1

@lru_cache(maxsize=16000)
def log_point(numerator):
    assert numerator>0
    shift=numerator.bit_length()-1
    mantissa=1<<shift
    # Select the greatest tabulated anchor below the normalized mantissa.
    i=((numerator-mantissa)<<TABLE_BITS)//mantissa
    a=numerator<<TABLE_BITS
    b=(TABLE_SIZE+i)*mantissa
    residue=residual_series(ratio(a-b,a+b))
    return add(add(ANCHORS[i],residue),scale(LOG_TWO,shift-BITS))

def log_range(box):
    lo,hi=box
    return log_point(lo)[0],log_point(hi)[1]


SLAB_SIZE = 27
ALPHABET_SIZE = 3


def size_patterns():
    return tuple((a, b, N-a-b) for a in range(SLAB_SIZE+1)
                 for b in range(a, (N-a)//2+1)
                 if (a,b,N-a-b) != (SLAB_SIZE,)*3)


def reference_profile():
    # A matching fixed coordinate adds one factor of (s + rho).
    matched = (54 << 11) | (36 << 5) | (10 << 1) | 1
    other = (27 << 11) | (9 << 5) | (1 << 1)
    return np.array([other] * 54 + [matched] * 27, dtype=np.int32)


def decode(k, packed):
    return (k, packed >> 11, (packed >> 5) & 63, (packed >> 1) & 15, packed & 1)


def polynomial_basis(rho, degree):
    s = divide(sub(ONE, rho), ALPHABET_SIZE)
    s_powers, r_powers = [ONE], [ONE]
    for _ in range(degree):
        s_powers.append(mul(s_powers[-1], s))
        r_powers.append(mul(r_powers[-1], rho))
    return tuple(mul(s_powers[degree-j], r_powers[j]) for j in range(degree+1))


def fiber_values(terms, center_basis, interval_basis, derivative_basis, prior, log_prior):
    for term in terms:
        k = term[0]
        center_u = tuple(sum(c*b[i] for c,b in zip(term,center_basis)) for i in (0,1))
        value = add(mul(center_u, sub(log_range(center_u), log_prior[k])), sub(prior[k],center_u))
        u = tuple(sum(c*b[i] for c,b in zip(term,interval_basis)) for i in (0,1))
        velocity = tuple(scale(b,3*(j+1)*term[j+1]-(4-j)*term[j])
                         for j,b in enumerate(derivative_basis))
        derivative = divide(tuple(sum(box[i] for box in velocity) for i in (0,1)),3)
        yield value, mul(derivative, sub(log_range(u),log_prior[k]))


def prepare(groups, ref):
    lookup = {}
    maxima = {0:Fraction(0)}
    assert any(np.array_equal(row, ref) for row in groups[SLAB_SIZE])
    for k, group in sorted(groups.items()):
        if k == 0:
            continue
        coefficient = ((3 * (group>>11) - 4*k)**2).sum(axis=1, dtype=np.int64)
        maxima[k] = Fraction(int(coefficient.max()), N*N*k)
        if k == SLAB_SIZE:
            continue
        keys, indices = np.unique(group, return_inverse=True)
        assert len(keys)<65536
        lookup[k] = ([decode(k,int(v)) for v in keys], indices.reshape(group.shape).astype(np.uint16))
    ref_keys, ref_weights = np.unique(ref, return_counts=True)
    reference = [(decode(SLAB_SIZE,int(p)), int(c)) for p,c in zip(ref_keys,ref_weights)]
    coefficient = sum(c*(3*t[1]-4*SLAB_SIZE)**2 for t,c in reference)
    assert Fraction(coefficient,N*N*SLAB_SIZE) == maxima[SLAB_SIZE] == Fraction(2,3)
    return lookup, maxima, reference


def upper_profile_sums(values, indices):
    # Upward rounding before integer accumulation keeps a rigorous upper bound.
    maximum = max(abs(v) for v in values)
    shift = max(0, maximum.bit_length() + N.bit_length() - 62)
    rounded = np.array([-(-v >> shift) for v in values],dtype=np.int64)
    return int(rounded[indices].sum(axis=1,dtype=np.int64).max()) << shift


def check_middle(lookup, reference, patterns, high, low):
    terms = tuple(sorted({t for terms,_ in lookup.values() for t in terms}
                         | {t for t,_ in reference}))
    prior = {k:ratio(k,N) for k in range(1,N+1)}
    log_prior = {k:log_range(p) for k,p in prior.items()}
    pending = [(SCALE>>high, SCALE-(SCALE>>low), 0)]
    covered = []
    tick = perf_counter()
    checked = 0
    while pending:
        left,right,depth = pending.pop()
        center = (left+right)//2
        radius = max(center-left,right-center)
        basis = polynomial_basis((center,center),4), polynomial_basis((left,right),4)
        derivative_basis = polynomial_basis((left,right),3)
        values = dict(zip(terms, fiber_values(terms,*basis,derivative_basis,prior,log_prior)))
        line_center = sum(values[t][0][0]*c for t,c in reference)*SCALE
        line_lower = line_center + radius*sum(values[t][1][0]*c for t,c in reference)
        line_upper = line_center - radius*sum(values[t][1][1]*c for t,c in reference)
        minimum = {0:0,SLAB_SIZE:0}
        for k, (shape_terms, indices) in lookup.items():
            a = [values[t][0][1]*SCALE + radius*values[t][1][1] for t in shape_terms]
            b = [values[t][0][1]*SCALE - radius*values[t][1][0] for t in shape_terms]
            ref_lower = k*line_lower - SLAB_SIZE*upper_profile_sums(a,indices)
            ref_upper = k*line_upper - SLAB_SIZE*upper_profile_sums(b,indices)
            minimum[k] = min(ref_lower,ref_upper)//SCALE
        bound = min(sum(minimum[k] for k in pattern) for pattern in patterns)
        checked += 1
        if checked % 25 == 0:
            print(f'{checked} nodes, {len(covered)} accepted, {perf_counter()-tick:.1f}s.',flush=True)
        if bound > 0:
            covered.append((depth,bound))
        else:
            assert depth < BITS-1 and left < center < right
            pending.extend(((left,center,depth+1),(center,right,depth+1)))
    return len(covered), max(d for d,_ in covered), min(b for _,b in covered)

def verify():
    groups = enumerate_profiles()
    assert set(groups) == set(range(N + 1))
    assert sum(map(len, groups.values())) == 763852
    assert len(groups[SLAB_SIZE]) == 10518
    lookup, maxima, reference = prepare(groups, reference_profile())
    del groups
    patterns = size_patterns()
    gap = 2 - max(sum(maxima[k] for k in pattern) for pattern in patterns)
    assert len(patterns) == 587 and gap == Fraction(6, 91)
    print(f'{len(patterns)} unbalanced size patterns. Quadratic gap {gap}.', flush=True)
    high, low = 8, 17
    cutoff = Fraction(1, 1 << high)
    assert gap - 12 * cutoff - gap * cutoff**2 * (1 + 2 * cutoff) > 0
    assert 19 * 6561 < 1 << low
    count, depth, bound = check_middle(lookup, reference, patterns, high, low)
    print(f'{count} intervals at depth {depth}, '
          f'gap at least {Fraction(bound, SLAB_SIZE * N * SCALE)} nats.', flush=True)


if __name__ == '__main__':
    verify()
