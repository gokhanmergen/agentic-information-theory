"""Exact three-coordinate certificates using coordinate-compressed fibers."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from operator import itemgetter

from verify_fibers import compiled_lower_bounds, signed_lower_components
from verify_ternary import BITS, ONE, SCALE, add, divide, log_range, mul, ratio, scale, sub


def height_matrices(q, heights=()):
    """Generate the downsets as heights decreasing along rows and columns."""
    if len(heights) == q * q:
        yield heights
        return
    i, j = divmod(len(heights), q)
    row_limit = heights[-1] if j else q
    column_limit = heights[-q] if i else q
    for height in range(min(row_limit, column_limit) + 1):
        yield from height_matrices(q, (*heights, height))


def profile(q, heights):
    pairs = tuple(product(range(q), repeat=2))
    size = sum(heights)
    xz = [sum(heights[q * x + y] > z for y in range(q)) for x, z in pairs]
    yz = [sum(heights[q * x + y] > z for x in range(q)) for y, z in pairs]
    x_counts = [sum(heights[q * x + y] for y in range(q)) for x in range(q)]
    y_counts = [sum(heights[q * x + y] for x in range(q)) for y in range(q)]
    z_counts = [sum(h > z for h in heights) for z in range(q)]
    counts = Counter()
    for x, y, z in product(range(q), repeat=3):
        xy_count = heights[q * x + y]
        matches = x_counts[x] + y_counts[y] + z_counts[z]
        matches_two = xy_count + xz[q * x + z] + yz[q * y + z]
        counts[size, matches, matches_two, int(z < xy_count)] += 1
    internal_edges = sum(d * (d - 1) for d in (*heights, *xz, *yz))
    is_slab = size == q * q and any(q * q in counts for counts in (x_counts, y_counts, z_counts))
    return tuple(sorted(counts.items())), internal_edges, is_slab


def enumerate_profiles(q, expected_sets, expected_profiles, edge_bound):
    profiles = defaultdict(set)
    reference, _, _ = profile(q, tuple(q if i < q else 0 for i in range(q * q)))
    max_edges = 0
    num_sets = 0
    pairs = tuple(product(range(q), repeat=2))
    for heights in height_matrices(q):
        size = sum(heights)
        if not size:
            continue
        num_sets += 1
        if heights > tuple(heights[q * j + i] for i, j in pairs):
            continue
        shape, edges, is_slab = profile(q, heights)
        profiles[size].add(shape)
        if size == q * q:
            assert (shape == reference) == is_slab
            if not is_slab:
                max_edges = max(max_edges, edges)
    assert num_sets == expected_sets and sum(map(len, profiles.values())) == expected_profiles
    assert max_edges == edge_bound
    return {k: sorted(shapes) for k, shapes in profiles.items()}, reference


def size_patterns(q):
    def extend(remaining, slots, least):
        if slots == 1:
            if remaining >= least:
                yield (remaining,)
            return
        for first in range(least, remaining // slots + 1):
            for tail in extend(remaining - first, slots - 1, first):
                yield (first, *tail)

    return tuple(sizes for length in range(1, q + 1)
                 for sizes in extend(q**3, length, 1) if sizes != (q * q,) * q)


def quadratic_numerator(q, shape):
    return sum(count * (q * c1 - 3 * k)**2 for (k, c1, _, _), count in shape)


def check_quadratic(q, profiles, reference, patterns, expected_gaps):
    n, size = q**3, q * q
    reference_coefficient = Fraction(quadratic_numerator(q, reference), n * n * size)
    assert reference_coefficient == Fraction(q - 1, q)
    best = {k: Fraction(max(quadratic_numerator(q, shape) for shape in shapes), n * n * k)
            for k, shapes in profiles.items()}
    next_best = Fraction(max(quadratic_numerator(q, shape)
                             for shape in profiles[size] if shape != reference), n * n * size)
    unbalanced = max(sum(best[k] for k in sizes) for sizes in patterns)
    assert (reference_coefficient - next_best, q * reference_coefficient - unbalanced) == expected_gaps


def posterior(q, term, rho):
    k, c1, c2, c3 = term
    s = divide(sub(ONE, rho), q)
    s2, rho2 = mul(s, s), mul(rho, rho)
    return add(add(scale(mul(s2, s), k), scale(mul(s2, rho), c1)),
               add(scale(mul(s, rho2), c2), scale(mul(rho, rho2), c3)))


def derivative(q, term, rho):
    k, c1, c2, c3 = term
    s = divide(sub(ONE, rho), q)
    return add(divide(scale(mul(s, s), q * c1 - 3 * k), q),
               add(divide(scale(mul(s, rho), 2 * q * c2 - 2 * c1), q),
                   divide(scale(mul(rho, rho), 3 * q * c3 - c2), q)))


def value_and_derivative(q, term, interval, center, prior, log_prior):
    k = term[0]
    u = posterior(q, term, (center, center))
    center_value = add(mul(u, sub(log_range(u), log_prior[k])), sub(prior[k], u))
    log_density = sub(log_range(posterior(q, term, interval)), log_prior[k])
    return center_value, mul(derivative(q, term, interval), log_density)


def prepare_differences(q, profiles, reference):
    size = q * q
    differences = defaultdict(list)
    for k, shapes in profiles.items():
        for shape in shapes:
            if shape == reference:
                continue
            counts = Counter({term: k * weight for term, weight in reference})
            counts.subtract({term: size * weight for term, weight in shape})
            differences[k].append(tuple((term, weight) for term, weight in counts.items() if weight))
    pairs = tuple(sorted({pair for group in differences.values() for shape in group for pair in shape}))
    key_index = {key: i for i, key in enumerate(pairs)}
    assert all(len(shape) > 1 for group in differences.values() for shape in group)
    compiled = {k: tuple(itemgetter(*(key_index[key] for key in shape)) for shape in group)
                for k, group in differences.items()}
    return pairs, compiled


def check_middle(q, profiles, reference, patterns, high, low):
    size = q * q
    pairs, compiled = prepare_differences(q, profiles, reference)
    terms = {term for term, _ in pairs}
    prior = {k: ratio(k, q**3) for k in profiles}
    log_prior = {k: log_range(p) for k, p in prior.items()}
    pending = [(SCALE >> high, SCALE - (SCALE >> low), 0)]
    accepted = []
    while pending:
        lo, hi, depth = pending.pop()
        center = (lo + hi) // 2
        radius = max(center - lo, hi - center)
        values = {term: value_and_derivative(q, term, (lo, hi), center, prior, log_prior)
                  for term in terms}
        components = signed_lower_components(values, pairs)
        lower = compiled_lower_bounds(components, pairs, radius, compiled)
        balanced = lower[size]
        lower[size] = min(0, balanced)
        unbalanced = min(sum(lower[k] for k in sizes) for sizes in patterns)
        bound = min(balanced, unbalanced)
        if bound > 0:
            accepted.append((depth, bound))
        else:
            assert depth < BITS - 1 and lo < center < hi
            pending.extend(((lo, center, depth + 1), (center, hi, depth + 1)))
    return len(accepted), max(depth for depth, _ in accepted), min(bound for _, bound in accepted)


def verify(q, sets, profiles, edges, gaps, patterns_count, high, low):
    shapes, reference = enumerate_profiles(q, sets, profiles, edges)
    patterns = size_patterns(q)
    assert len(patterns) == patterns_count
    check_quadratic(q, shapes, reference, patterns, gaps)
    print(f'{sets:,} nonempty compressed fibers, {profiles:,} profiles, '
          f'{len(patterns):,} unbalanced size patterns. Endpoints checked.', flush=True)
    intervals, depth, bound = check_middle(q, shapes, reference, patterns, high, low)
    print(f'{intervals} certified intervals at maximum depth {depth}.')
    print(f'Gap at least {Fraction(bound, q**5 * SCALE)} nats for the certified comparisons.')


if __name__ == '__main__':
    verify(q=3, sets=979, profiles=225, edges=30,
           gaps=(Fraction(4, 27), Fraction(1, 6)), patterns_count=74, high=14, low=24)
