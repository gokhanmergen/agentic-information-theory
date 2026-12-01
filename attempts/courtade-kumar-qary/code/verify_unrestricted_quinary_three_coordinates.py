"""Certify three-coordinate size patterns using bounds on sorted slice posteriors."""
from fractions import Fraction
from itertools import combinations_with_replacement, groupby, product
from math import lcm
from time import perf_counter

import numpy as np

from verify_ternary import ONE, SCALE, add, divide, log_range, mul, ratio, scale, sub


Q = 5
N = Q**3
PAIR = Q**2
SLAB = PAIR
SUM_SCALE = 1 << 47
FLOAT_INF = np.float64('inf')


def lower(x):
    return np.nextafter(x, -FLOAT_INF)


def upper(x):
    return np.nextafter(x, FLOAT_INF)


def binary64(box):
    return lower(box[0]/SCALE), upper(box[1]/SCALE)


LOG_TWO = binary64(log_range(scale(ONE, 2)))
ANCHORS = np.array([binary64(log_range(ratio(256+i, 256))) for i in range(256)])


def log_point_bounds(x):
    """Enclose log of positive binary64 numbers without floating-point log."""
    assert np.all(np.isfinite(x)) and np.all(x > 0)
    m, e = np.frexp(x)
    t = 2*m
    index = ((t-1)*256).astype(np.int64)
    a = 1 + index/256
    # Subtraction is exact by Sterbenz's lemma. All series terms are nonnegative.
    numerator = t-a
    w_l = np.maximum(0., lower(numerator/upper(t+a)))
    w_h = upper(numerator/lower(t+a))
    w2_l = np.maximum(0., lower(w_l*w_l))
    w2_h = upper(w_h*w_h)
    s_l = lower(1 + lower(w2_l * lower(lower(1/3) + lower(w2_l*lower(1/5)))))
    s_h = upper(1 + upper(w2_h * upper(upper(1/3) + upper(w2_h*upper(1/5)))))
    rem_l = lower((2*w_l)*s_l)
    # w <= 1/512 exactly, so the omitted positive atanh tail is below 2^-62.
    rem_h = upper(upper((2*w_h)*s_h) + 2.**-62)
    e = e-1
    two_l = lower(e*np.where(e < 0, LOG_TWO[1], LOG_TWO[0]))
    two_h = upper(e*np.where(e < 0, LOG_TWO[0], LOG_TWO[1]))
    return (lower(lower(ANCHORS[index, 0]+two_l)+rem_l),
            upper(upper(ANCHORS[index, 1]+two_h)+rem_h))


def positive_polynomial(coefficients, boxes, denominator):
    """Evaluate nonnegative coefficients against interval-enclosed basis values."""
    lo = hi = 0.
    for column, (a, b) in zip(coefficients.T, boxes):
        lo = lower(lo+lower(column*a))
        hi = upper(hi+upper(column*b))
    return lower(lo/denominator), upper(hi/denominator)


def multiply_bounds(a, b, c, d):
    ac, ad, bc, bd = a*c, a*d, b*c, b*d
    return lower(np.minimum(np.minimum(ac, ad), np.minimum(bc, bd))), upper(
        np.maximum(np.maximum(ac, ad), np.maximum(bc, bd)))


def vector_enclosures(coefficients, k, b0, b1, bd, denominator, q=Q):
    """Upper bound signed profile terms at center and enclose their derivatives."""
    _, prior_high = binary64(ratio(k, q**3))
    lp_low, lp_high = binary64(log_range(ratio(k, q**3)))
    center_lo, center_hi = positive_polynomial(coefficients, b0, denominator)
    center_log_hi = upper(log_point_bounds(center_hi)[1]-lp_low)
    center_hi_product = upper(np.maximum(center_lo*center_log_hi, center_hi*center_log_hi))
    center = upper(center_hi_product + upper(prior_high-center_lo))
    u_lo, u_hi = positive_polynomial(coefficients, b1, denominator)
    l_lo = lower(log_point_bounds(u_lo)[0]-lp_high)
    l_hi = upper(log_point_bounds(u_hi)[1]-lp_low)
    velocity_lo = velocity_hi = 0.
    for j, (a, b) in enumerate(bd):
        column = q*(j+1)*coefficients[:, j+1] - (3-j)*coefficients[:, j]
        velocity_lo = lower(velocity_lo + lower(column*np.where(column < 0, b, a)))
        velocity_hi = upper(velocity_hi + upper(column*np.where(column < 0, a, b)))
    velocity_lo = lower(velocity_lo/(q*denominator))
    velocity_hi = upper(velocity_hi/(q*denominator))
    slope_lo, slope_hi = multiply_bounds(velocity_lo, velocity_hi, l_lo, l_hi)
    return center, slope_lo, slope_hi


def selected_patterns():
    """Enumerate output-size patterns, padding with zeros for unused labels."""
    result = []
    for prefix in combinations_with_replacement(range(N//2+1), Q-1):
        last = N - sum(prefix)
        if last < prefix[-1]:
            continue
        pattern = (*prefix, last)
        if pattern not in ((SLAB,)*Q, (0, 0, 0, 0, N)):
            result.append(pattern)
    assert len(result) == 106850
    return np.array(result, dtype=np.int64)


def concave_slopes(prefix):
    """Slopes of the least concave majorant of integer prefix sums."""
    boundary = []
    for i, value in enumerate(prefix):
        while len(boundary) >= 2:
            a, b = boundary[-2:]
            if (prefix[b] - prefix[a]) * (i-b) >= (value-prefix[b]) * (b-a):
                break
            boundary.pop()
        boundary.append(i)
    return [Fraction(prefix[b] - prefix[a], b-a)
            for a, b in zip(boundary, boundary[1:]) for _ in range(b-a)]


def integer_majorant(slopes, denominator):
    # A constant-slope block has exact prefix totals at both ends.
    # Put its residual integer units first to dominate all interior prefixes.
    result = []
    for slope, run in groupby(slopes):
        length = sum(1 for _ in run)
        total = slope*denominator*length
        assert total.denominator == 1
        low, residual = divmod(int(total), length)
        result.extend([low+1]*residual)
        result.extend([low]*(length-residual))
    return sorted(result, reverse=True)


def pair_majorants(q=Q, rounded_scale=None):
    """Majorize row-plus-column counts at each size and maximum side length."""
    pair = q*q
    maxima = np.full((pair+1, q+1, pair+1), -1, dtype=np.int64)
    for widths in combinations_with_replacement(range(q+1), q):
        heights = tuple(sum(width > j for width in widths) for j in range(q))
        counts = sorted((a+b for a, b in product(widths, heights)), reverse=True)
        extent = max(max(widths), max(heights))
        target = maxima[sum(widths), extent:]
        np.maximum(target, np.r_[0, np.cumsum(counts)], out=target)
    feasible = maxima[:, :, 0] == 0
    slopes = {(int(k), int(e)): concave_slopes(maxima[k, e].tolist())
              for k, e in zip(*np.where(feasible))}
    assert all(sum(row) == 2*q*k for (k, _), row in slopes.items())
    denominator = rounded_scale
    if denominator is None:
        denominator = lcm(*(v.denominator for row in slopes.values() for v in row))
    scaled = np.zeros((pair+1, q+1, pair), dtype=np.int64)
    for (k, extent), row in slopes.items():
        if rounded_scale is None:
            values = [int(denominator*v) for v in row]
        else:
            values = integer_majorant(row, denominator)
        assert sum(values) == 2*q*k*denominator
        scaled[k, extent] = values
    membership = (np.arange(pair+1)[:, None] > np.arange(pair)).astype(np.int64)
    return scaled, membership, feasible, denominator


def extent_bounds(sizes, q=Q):
    """Necessary slice extents when the given axis has largest squared marginal."""
    totals = sizes.sum(axis=1)
    squares = (sizes*sizes).sum(axis=1)
    mean_ceilings = (sizes+q-1)//q
    decreases = np.maximum(sizes[:, :, None]-sizes[:, None, :], 0)
    extent = np.zeros(sizes.shape, dtype=np.int64)
    for width in range(1, q+1):
        row = np.maximum(mean_ceilings[:, None, :], width-decreases).sum(axis=2)
        fits = (q-1)*row**2 + (totals[:, None]-row)**2 <= (q-1)*squares[:, None]
        extent[fits] = width
    return extent


def make_profiles(sizes):
    counts, inside, feasible, denominator = pair_majorants()
    slice_sets = np.array([s for s in combinations_with_replacement(range(PAIR+1), Q)
                           if sum(s) in sizes or s == (0, 0, 0, 0, PAIR)], dtype=np.int64)
    extents = extent_bounds(slice_sets)
    valid = feasible[slice_sets, extents].all(axis=1)
    slice_sets, extents = slice_sets[valid], extents[valid]
    cardinalities = slice_sets.sum(axis=1)
    bits = int(counts.max()+Q*denominator).bit_length()
    mask = (1 << bits)-1
    groups = {}
    reference = None
    for k in sorted(set(cardinalities.tolist())):
        mask_for_size = cardinalities == k
        sizes, limits = slice_sets[mask_for_size], extents[mask_for_size]
        d, z = counts[sizes, limits], inside[sizes]
        c1 = d.sum(axis=1, keepdims=True) + denominator*sizes[:, :, None]
        c2 = d + denominator*z.sum(axis=1, keepdims=True)
        # The packed keys store exact multiples of a common integer denominator.
        assert int(c1.max()).bit_length()+bits+1 < 63
        found = ((((c1 << bits) | c2) << 1) | z).reshape(-1, N)
        terms, inverse = np.unique(found, return_inverse=True)
        ins = inverse.reshape(found.shape)
        assert len(terms) < 2**16
        keys = [(k, int(v) >> (bits+1), (int(v) >> 1) & mask, int(v) & 1) for v in terms]
        if k == SLAB:
            assert len(found) == 1
            reference = (keys, ins)
        else:
            groups[k] = (keys, ins.astype(np.uint16))
    assert reference is not None and set(groups) == set(range(1, N)) - {SLAB}
    return groups, reference, denominator


def basis(retention, degree, q=Q):
    s = divide(sub(ONE, retention), q)
    shapes = [ONE]
    for _ in range(degree):
        shapes = [mul(shapes[0], s)] + [mul(value, retention) for value in shapes]
    return shapes


def term_enclosures(term, center_basis, interval_basis, derivative_basis, denominator,
                    prior, log_prior, q=Q):
    k, c1, c2, member = term
    coeffs = (k*denominator, c1, c2, member*denominator)
    def evaluate(values):
        return divide(tuple(sum(c*v[i] for c, v in zip(coeffs, values)) for i in (0, 1)),
                      denominator)
    midpoint = evaluate(center_basis)
    value = add(mul(midpoint, sub(log_range(midpoint), log_prior)), sub(prior, midpoint))
    likelihood = evaluate(interval_basis)
    log_density = sub(log_range(likelihood), log_prior)
    terms = [scale(b, q*(j+1)*coeffs[j+1]-(3-j)*coeffs[j])
             for j, b in enumerate(derivative_basis)]
    velocity = divide(tuple(sum(v[i] for v in terms) for i in (0, 1)), q*denominator)
    return value, mul(velocity, log_density)


def sum_upper(values, choices):
    # Scaling by a power of two is exact. Round upward before signed accumulation.
    rounded = np.ceil(values*SUM_SCALE)
    assert np.max(abs(rounded)) < 2**54
    return int(rounded.astype(np.int64)[choices].sum(axis=1, dtype=np.int64).max())


def verify_middle(patterns, groups, reference, denominator):
    prior = {k: ratio(k, N) for k in (*groups, SLAB)}
    log_prior = {k: log_range(value) for k, value in prior.items()}
    pending = [(SCALE >> 12, SCALE-(SCALE >> 15), 0)]
    covered = []
    checked = 0
    tick = perf_counter()
    coefficients = {k: np.array([(k*denominator, x, y, z*denominator) for _, x, y, z in keys],
                                dtype=np.float64)
                    for k, (keys, _) in groups.items()}
    while pending:
        lo, hi, depth = pending.pop()
        mid = (lo+hi)//2
        radii = (mid-lo, hi-mid)
        b0, b1, bd = basis((mid, mid), 3), basis((lo, hi), 3), basis((lo, hi), 2)
        def values(keys, k):
            return [term_enclosures(t, b0, b1, bd, denominator, prior[k], log_prior[k])
                    for t in keys]
        keys, indices = reference
        terms = values(keys, SLAB)
        weights = np.bincount(indices.ravel()).tolist()
        ref_center = sum(v[0][0]*w for v, w in zip(terms, weights))*SCALE
        ref_start = (ref_center-radii[0]*sum(v[1][1]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
        ref_end = (ref_center+radii[1]*sum(v[1][0]*w for v, w in zip(terms, weights)))*SUM_SCALE//SCALE**2
        v0, v1, vd = ([binary64(box) for box in boxes] for boxes in (b0, b1, bd))
        radius_left = binary64((radii[0], radii[0]))
        radius_right = binary64((radii[1], radii[1]))
        by_size = [0]*(N+1)
        for k, (_, indices) in groups.items():
            center_hi, slope_lo, slope_hi = vector_enclosures(coefficients[k], k, v0, v1, vd, denominator)
            left = upper(center_hi + upper(-slope_lo*np.where(slope_lo < 0, radius_left[1], radius_left[0])))
            right = upper(center_hi + upper(slope_hi*np.where(slope_hi < 0, radius_right[0], radius_right[1])))
            gap_left = k*ref_start-SLAB*sum_upper(left, indices)
            gap_right = k*ref_end-SLAB*sum_upper(right, indices)
            by_size[k] = min(gap_left, gap_right)
        shift = max(0, max(map(abs, by_size)).bit_length()+Q.bit_length()-62)
        lookup = np.array([v >> shift for v in by_size], dtype=np.int64)
        bound = int(lookup[patterns].sum(axis=1, dtype=np.int64).min()) << shift
        checked += 1
        if checked % 15 == 0 or checked == 1:
            print(f'{checked} nodes, {len(covered)} accepted, depth {depth}, '
                  f'{perf_counter()-tick:.1f}s.', flush=True)
        if bound > 0:
            covered.append((depth, bound))
        else:
            assert depth < 42 and lo < mid < hi
            pending.extend(((mid, hi, depth+1), (lo, mid, depth+1)))
    return len(covered), max(d for d, _ in covered), Fraction(min(v for _, v in covered), SLAB*N*SUM_SCALE)


if __name__ == '__main__':
    patterns = selected_patterns()
    sizes = set(patterns.ravel().tolist()) - {0, SLAB}
    groups, reference, denominator = make_profiles(sizes)
    print(f'{len(patterns):,} patterns, {len(groups)} sizes, denominator {denominator}, '
          f'{sum(len(keys) for keys, _ in groups.values()):,} coefficients, '
          f'{sum(len(indices) for _, indices in groups.values()):,} slice-size vectors.', flush=True)
    print(verify_middle(patterns, groups, reference, denominator), flush=True)
