"""Verify the balanced ternary comparison with four coordinates."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb
from operator import itemgetter

from verify_fibers import compiled_lower_bounds, signed_lower_components
from verify_ternary import BITS, ONE, SCALE, ZERO, add, divide, log_range, mul, ratio, scale, sub
from verify_ternary_three_coordinates import height_matrices


Q = 3
SIZE = 27
N = 81
WORDS = tuple(product(range(Q), repeat=3))
MATCHES = tuple(tuple(sum(a == b for a, b in zip(x, y)) for x in WORDS) for y in WORDS)
BINOMIAL = tuple(tuple(comb(m, j) for j in range(4)) for m in range(4))


def compressed_balanced_profiles():
    slices, sizes = [], defaultdict(list)
    for heights in height_matrices(Q):
        cells = [i for i, (x, y, z) in enumerate(WORDS) if z < heights[Q*x+y]]
        k = len(cells)
        mask = sum(1 << i for i in cells)
        stats = []
        for matches in MATCHES:
            counts = [0] * 4
            for i in cells:
                counts[matches[i]] += 1
            stats.append(tuple(sum(counts[m]*BINOMIAL[m][j] for m in range(j, 4))
                               for j in range(1, 4)))
        internal = sum(MATCHES[i][j] == 2 for i in cells for j in cells)
        item = (mask, k, stats, internal)
        slices.append(item)
        sizes[k].append(item)

    def make_profile(top, middle, bottom):
        layers = (top, middle, bottom)
        counts = Counter()
        for a, b, c in zip(top[2], middle[2], bottom[2]):
            c1, c2, c3 = (a[j] + b[j] + c[j] for j in range(3))
            for j, stats in enumerate((a, b, c)):
                counts[c1 + layers[j][1], c2 + stats[0], c3 + stats[1], stats[2]] += 1
        return tuple(sorted(counts.items()))

    reference = make_profile(sizes[27][0], sizes[0][0], sizes[0][0])
    slab_masks = {sum(1 << i for i, word in enumerate(product(range(Q), repeat=4)) if word[j] == 0)
                  for j in range(4)}
    profiles = set()
    max_edges = 0
    seen = 0
    for middle in slices:
        mid, mid_size, _, mid_edges = middle
        for bottom in slices:
            bot, bot_size, _, bot_edges = bottom
            top_size = SIZE - mid_size - bot_size
            if top_size < mid_size or bot_size > mid_size or bot & ~mid:
                continue
            for top in sizes.get(top_size, ()):
                if mid & ~top[0]:
                    continue
                shape = make_profile(top, middle, bottom)
                joined = top[0] | (mid << 27) | (bot << 54)
                assert (shape == reference) == (joined in slab_masks)
                seen += 1
                profiles.add(shape)
                if shape != reference:
                    edges = top[3] + mid_edges + bot_edges + 2*(mid_size + 2*bot_size)
                    max_edges = max(max_edges, edges)

    def quadratic_numerator(shape):
        return sum(weight*(Q*c1 - 4*SIZE)**2 for (c1, *_), weight in shape)

    nearest = max(quadratic_numerator(shape) for shape in profiles if shape != reference)
    gap = Fraction(quadratic_numerator(reference) - nearest, N*N*SIZE)
    assert (seen, len(profiles), max_edges, gap) == (242907, 10518, 152, Fraction(46,729))
    print(f'{seen:,} balanced order ideals, {len(profiles):,} profiles, '
          f'{max_edges} internal edges. Quadratic gap {gap}.', flush=True)
    return profiles, reference


def powers(x):
    result = [ONE]
    for _ in range(4):
        result.append(mul(result[-1], x))
    return result


def u_and_derivative(term, rho):
    coefficients = (SIZE, *term)
    s = powers(divide(sub(ONE, rho), 3))
    r = powers(rho)
    value, derivative = ZERO, ZERO
    for j, count in enumerate(coefficients):
        value = add(value, scale(mul(s[4 - j], r[j]), count))
    for j in range(4):
        numerator = 3 * (j + 1) * coefficients[j + 1] - (4 - j) * coefficients[j]
        derivative = add(derivative, divide(scale(mul(s[3 - j], r[j]), numerator), 3))
    return value, derivative


def verify():
    profiles, reference = compressed_balanced_profiles()
    differences = []
    for shape in sorted(profiles):
        if shape == reference:
            continue
        counts = Counter(dict(reference))
        counts.subtract(dict(shape))
        differences.append(tuple((term, count) for term, count in counts.items() if count))
    pairs = tuple(sorted({pair for shape in differences for pair in shape}))
    index = {pair: i for i, pair in enumerate(pairs)}
    compiled = {SIZE: tuple(itemgetter(*(index[pair] for pair in shape)) for shape in differences)}
    terms = {term for term, _ in pairs}
    prior = ratio(1, 3)
    log_prior = log_range(prior)
    pending = [(SCALE >> 18, SCALE - (SCALE >> 28), 0)]
    accepted = []
    while pending:
        lower, upper, depth = pending.pop()
        center = (lower + upper) // 2
        radius = max(center - lower, upper - center)
        values = {}
        for term in terms:
            u, _ = u_and_derivative(term, (center, center))
            value = add(mul(u, sub(log_range(u), log_prior)), sub(prior, u))
            u, derivative = u_and_derivative(term, (lower, upper))
            values[term] = value, mul(derivative, sub(log_range(u), log_prior))
        components = signed_lower_components(values, pairs)
        bound = compiled_lower_bounds(components, pairs, radius, compiled)[SIZE]
        if bound > 0:
            accepted.append((depth, bound))
        else:
            assert depth < BITS - 1 and lower < center < upper
            pending.extend(((lower, center, depth + 1), (center, upper, depth + 1)))
    print(f'{len(accepted)} accepted intervals at depth {max(d for d, _ in accepted)}. '
          f'Gap at least {Fraction(min(b for _, b in accepted), N * SCALE)} nats.')


if __name__ == '__main__':
    verify()
