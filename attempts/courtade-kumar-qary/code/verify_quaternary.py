"""Check the quaternary length-two comparison by enumerating individual fibers."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product

from verify_ternary import BITS, ONE, SCALE, ZERO, add, divide, log_range, mul, ratio, scale, sub


Q = 4
N = Q * Q
WORDS = tuple(product(range(Q), repeat=2))
LEFT = SCALE >> 14
RIGHT = SCALE - (SCALE >> 32)
LOG_PRIOR = {k: log_range(ratio(k, N)) for k in range(1, N + 1)}


def enumerate_profiles():
    profiles = defaultdict(set)
    line_profile = None
    line_count = 0
    for mask in range(1, 1 << N):
        inside = tuple((mask >> i) & 1 for i in range(N))
        fiber = [x for x, member in zip(WORDS, inside) if member]
        k = len(fiber)
        rows = Counter(i for i, j in fiber)
        columns = Counter(j for i, j in fiber)
        profile = tuple(sorted(Counter(
            ((k, rows[i] + columns[j], member)
             for (i, j), member in zip(WORDS, inside)),
        ).items()))
        profiles[k].add(profile)
        if k == Q:
            is_line = len(rows) == 1 or len(columns) == 1
            if is_line:
                if line_profile is None:
                    line_profile = profile
                assert profile == line_profile
                line_count += 1
            else:
                degrees = tuple(rows.values()) + tuple(columns.values())
                assert sum(d * (d - 1) for d in degrees) <= 8
                assert profile != (((4, 1, 0), 12), ((4, 5, 1), 4))
    assert line_profile == (((4, 1, 0), 12), ((4, 5, 1), 4))
    assert line_count == 8
    assert sum(map(len, profiles.values())) == 178
    return {k: sorted(shapes) for k, shapes in profiles.items()}, line_profile


def quadratic_coefficient(profile):
    return sum(Fraction(count * (Q * d - 2 * k)**2, N * N * k)
               for (k, d, inside), count in profile)


def size_partitions():
    return [sizes for length in range(1, Q + 1)
            for sizes in combinations_with_replacement(range(1, N + 1), length)
            if sum(sizes) == N and sizes != (Q,) * Q]


def check_quadratic(profiles, line, partitions):
    best = {k: max(map(quadratic_coefficient, shapes)) for k, shapes in profiles.items()}
    assert quadratic_coefficient(line) == Fraction(3, 4)
    assert all(quadratic_coefficient(shape) <= Fraction(1, 2)
               for shape in profiles[Q] if shape != line)
    assert max(sum(best[k] for k in sizes) for sizes in partitions) == Fraction(27, 10)


def signed_profiles(profiles, line):
    result = defaultdict(list)
    for k, shapes in profiles.items():
        for shape in shapes:
            if shape == line:
                continue
            counts = Counter({term: k * count for term, count in line})
            counts.subtract({term: Q * count for term, count in shape})
            result[k].append(tuple((term, count) for term, count in counts.items() if count))
    return result


def posterior(term, rho):
    k, d, inside = term
    s = divide(sub(ONE, rho), Q)
    return add(add(scale(mul(s, s), k), scale(mul(s, rho), d)),
               scale(mul(rho, rho), inside))


def value_and_derivative(term, interval, center):
    k, d, inside = term
    center_u = posterior(term, (center, center))
    value = add(mul(center_u, sub(log_range(center_u), LOG_PRIOR[k])),
                sub(ratio(k, N), center_u))
    u = posterior(term, interval)
    du = divide(add(scale(ONE, Q * d - 2 * k),
                    scale(interval, 2 * (k - Q * d + N * inside))), N)
    return value, mul(du, sub(log_range(u), LOG_PRIOR[k]))


def gap_lower_bound(shape, terms, radius):
    value, derivative = ZERO, ZERO
    for term, count in shape:
        v, d = terms[term]
        value = add(value, scale(v, count))
        derivative = add(derivative, scale(d, count))
    max_abs_derivative = max(abs(endpoint) for endpoint in derivative)
    return value[0] - mul((max_abs_derivative,) * 2, (radius,) * 2)[1]


def check_middle(differences, partitions):
    posterior_terms = {term for shapes in differences.values()
                       for shape in shapes for term, count in shape}
    pending = [(LEFT, RIGHT, 0)]
    covered = []
    while pending:
        left, right, depth = pending.pop()
        center = (left + right) // 2
        radius = max(center - left, right - center)
        terms = {term: value_and_derivative(term, (left, right), center)
                 for term in posterior_terms}
        minimum = {k: min(gap_lower_bound(shape, terms, radius) for shape in shapes)
                   for k, shapes in differences.items()}
        nonline_gap = minimum[Q]
        minimum[Q] = min(0, nonline_gap)
        unbalanced_gap = min(sum(minimum[k] for k in sizes) for sizes in partitions)
        bound = min(nonline_gap, unbalanced_gap)
        if bound > 0:
            covered.append((depth, bound))
            continue
        assert depth < BITS - 1 and left < center < right
        pending.extend(((left, center, depth + 1), (center, right, depth + 1)))
    return len(covered), max(depth for depth, bound in covered), min(bound for depth, bound in covered)


if __name__ == '__main__':
    profiles, line = enumerate_profiles()
    partitions = size_partitions()
    assert len(partitions) == 63
    check_quadratic(profiles, line, partitions)
    intervals, depth, bound = check_middle(signed_profiles(profiles, line), partitions)
    print('65,535 nonempty fibers: 178 profiles, 63 unbalanced size partitions.')
    print(f'{intervals} intervals, maximum bisection depth {depth}.')
    print(f'Smallest certified gap in nats: {Fraction(bound, Q * N * SCALE)}.')
