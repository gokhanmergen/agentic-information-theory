"""Exact two-coordinate q-ary comparisons via individual-fiber profiles."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from operator import itemgetter

from verify_ternary import BITS, ONE, SCALE, ZERO, add, divide, log_range, mul, ratio, scale, sub


def sorted_grids(q):
    """Generate every grid whose rows and columns are lexicographically sorted."""
    masks = range(1 << q)
    boundaries = (1 << (q - 1)) - 1
    descents = [(mask >> 1) & ~mask for mask in masks]
    ascents = [mask & ~(mask >> 1) & boundaries for mask in masks]
    allowed = [tuple(mask for mask in masks if not descents[mask] & ~strict)
               for strict in range(1 << (q - 1))]

    def extend(prefix, first, strict):
        if len(prefix) == q:
            yield prefix
            return
        for mask in allowed[strict]:
            if mask >= first:
                yield from extend((*prefix, mask), mask, strict | ascents[mask])

    return extend((), 0, 0)


def enumerate_profiles(q):
    n = q * q
    rows = tuple(tuple((mask >> j) & 1 for j in range(q)) for mask in range(1 << q))
    weights = tuple(map(sum, rows))
    line = (((q, 1, 0), n - q), ((q, q + 1, 1), q))
    profiles = defaultdict(set)
    max_internal_edges = 0
    line_count = 0
    nonempty_grids = 0
    for masks in sorted_grids(q):
        row_counts = tuple(weights[r] for r in masks)
        k = sum(row_counts)
        if not k:
            continue
        nonempty_grids += 1
        column_counts = tuple(map(sum, zip(*(rows[r] for r in masks))))
        counts = Counter(
            (k, row_counts[i] + column_counts[j], rows[r][j])
            for i, r in enumerate(masks) for j in range(q)
        )
        profile = tuple(sorted(counts.items()))
        profiles[k].add(profile)
        if k == q:
            is_line = q in row_counts or q in column_counts
            assert (profile == line) == is_line
            if is_line:
                line_count += 1
            else:
                degrees = row_counts + column_counts
                internal_edges = sum(d * (d - 1) for d in degrees)
                max_internal_edges = max(max_internal_edges, internal_edges)
    assert line_count == 2
    return {k: sorted(shapes) for k, shapes in profiles.items()}, line, max_internal_edges, nonempty_grids


def quadratic_coefficient(q, profile):
    return sum(Fraction(count * (q * d - 2 * k)**2, q**4 * k)
               for (k, d, inside), count in profile)


def size_partitions(q):
    n = q * q
    return [sizes for length in range(1, q + 1)
            for sizes in combinations_with_replacement(range(1, n + 1), length)
            if sum(sizes) == n and sizes != (q,) * q]


def check_quadratic(q, profiles, line, partitions, expected_gaps):
    best = {k: max(quadratic_coefficient(q, shape) for shape in shapes)
            for k, shapes in profiles.items()}
    reference = quadratic_coefficient(q, line)
    assert reference == Fraction(q - 1, q)
    balanced_gap = reference - max(quadratic_coefficient(q, shape)
                                   for shape in profiles[q] if shape != line)
    unbalanced_gap = q * reference - max(sum(best[k] for k in sizes) for sizes in partitions)
    assert (balanced_gap, unbalanced_gap) == expected_gaps


def signed_profiles(q, profiles, line):
    result = defaultdict(list)
    for k, shapes in profiles.items():
        for shape in shapes:
            if shape == line:
                continue
            counts = Counter({term: k * count for term, count in line})
            counts.subtract({term: q * count for term, count in shape})
            result[k].append(tuple((term, count) for term, count in counts.items() if count))
    return result


def posterior(q, term, rho):
    k, d, inside = term
    s = divide(sub(ONE, rho), q)
    return add(add(scale(mul(s, s), k), scale(mul(s, rho), d)),
               scale(mul(rho, rho), inside))


def value_and_derivative(q, term, interval, center, prior, log_prior):
    k, d, inside = term
    n = q * q
    center_u = posterior(q, term, (center, center))
    value = add(mul(center_u, sub(log_range(center_u), log_prior[k])),
                sub(prior[k], center_u))
    u = posterior(q, term, interval)
    du = divide(add(scale(ONE, q * d - 2 * k),
                    scale(interval, 2 * (k - q * d + n * inside))), n)
    return value, mul(du, sub(log_range(u), log_prior[k]))


def gap_lower_bound(shape, terms, radius):
    value, derivative = ZERO, ZERO
    for term, count in shape:
        v, d = terms[term]
        value = add(value, scale(v, count))
        derivative = add(derivative, scale(d, count))
    max_abs_derivative = max(abs(endpoint) for endpoint in derivative)
    return value[0] - mul((max_abs_derivative,) * 2, (radius,) * 2)[1]


def signed_lower_components(terms, terms_and_counts):
    """Cache products shared by the profile lower bounds on one interval."""
    components = {}
    for term, count in terms_and_counts:
        value, derivative = terms[term]
        if count > 0:
            components[term, count] = (count * value[0], count * derivative[0], count * derivative[1])
        else:
            components[term, count] = (count * value[1], count * derivative[1], count * derivative[0])
    return components


def compiled_lower_bounds(components, terms_and_counts, radius, profiles):
    """Evaluate the two signed linear lower bounds using exact integer sums."""
    left, right = [], []
    for key in terms_and_counts:
        value, lower, upper = components[key]
        left.append(value * SCALE + radius * lower)
        right.append(value * SCALE - radius * upper)
    return {k: min(min(sum(take(left)) for take in group),
                   min(sum(take(right)) for take in group)) // SCALE
            for k, group in profiles.items()}


def check_middle(q, endpoints, differences, partitions=None, *, aggregate=None):
    n = q * q
    prior = {k: ratio(k, n) for k in range(1, n + 1)}
    log_prior = {k: log_range(p) for k, p in prior.items()}
    posterior_terms = {term for shapes in differences.values()
                       for shape in shapes for term, count in shape}
    if aggregate is not None:
        terms_and_counts = tuple(sorted({item for shapes in differences.values()
                                         for shape in shapes for item in shape}))
        indices = {key: i for i, key in enumerate(terms_and_counts)}
        assert all(len(shape) > 1 for shapes in differences.values() for shape in shapes)
        compiled = {k: tuple(itemgetter(*(indices[key] for key in shape)) for shape in shapes)
                    for k, shapes in differences.items()}
        del differences
    first, last = endpoints
    pending = [(first, last, 0)]
    covered = []
    while pending:
        left, right, depth = pending.pop()
        center = (left + right) // 2
        radius = max(center - left, right - center)
        terms = {term: value_and_derivative(q, term, (left, right), center, prior, log_prior)
                 for term in posterior_terms}
        if aggregate is None:
            minimum = {k: min(gap_lower_bound(shape, terms, radius) for shape in shapes)
                       for k, shapes in differences.items()}
        else:
            components = signed_lower_components(terms, terms_and_counts)
            minimum = compiled_lower_bounds(components, terms_and_counts, radius, compiled)
        nonline_gap = minimum[q]
        minimum[q] = min(0, nonline_gap)
        if aggregate is None:
            unbalanced_gap = min(sum(minimum[k] for k in sizes) for sizes in partitions)
        else:
            unbalanced_gap = aggregate(minimum)
        bound = min(nonline_gap, unbalanced_gap)
        if bound > 0:
            covered.append((depth, bound))
            continue
        assert depth < BITS - 1 and left < center < right
        pending.extend(((left, center, depth + 1), (center, right, depth + 1)))
    return len(covered), max(depth for depth, bound in covered), min(bound for depth, bound in covered)


def verify(q, high_exponent, low_exponent, profile_count, partition_count, internal_edges, gaps):
    n = q * q
    profiles, line, max_internal_edges, grids = enumerate_profiles(q)
    partitions = size_partitions(q)
    assert sum(map(len, profiles.values())) == profile_count
    assert len(partitions) == partition_count
    assert max_internal_edges == internal_edges
    check_quadratic(q, profiles, line, partitions, gaps)
    endpoints = SCALE >> high_exponent, SCALE - (SCALE >> low_exponent)
    intervals, depth, bound = check_middle(q, endpoints, signed_profiles(q, profiles, line), partitions)
    print(f'{grids:,} nonempty grids with sorted rows and columns: {profile_count:,} profiles, '
          f'{partition_count} unbalanced size partitions.')
    print(f'{intervals} intervals, maximum bisection depth {depth}.')
    print(f'Smallest certified gap in nats: {Fraction(bound, q * n * SCALE)}.')
