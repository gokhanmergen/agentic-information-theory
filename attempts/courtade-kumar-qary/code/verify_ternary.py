"""Check the ternary length-two comparison on the entire middle noise interval.

All bounds use integers. A pair (L, U) encloses [L/SCALE, U/SCALE].
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction

BITS = 128
SCALE = 1 << BITS
TERMS = 44
ZERO = (0, 0)
ONE = (SCALE, SCALE)
if not __debug__:
    raise RuntimeError('Run the verifier with assertions enabled.')

WORDS = tuple(product(range(3), repeat=2))
DICTATOR = tuple(x[0] for x in WORDS)


def ratio(a, b):
    assert b > 0
    return a * SCALE // b, -(-a * SCALE // b)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def mul(x, y):
    terms = tuple(a * b for a in x for b in y)
    return min(terms) // SCALE, -(-max(terms) // SCALE)


def scale(x, factor):
    a, b = x[0] * factor, x[1] * factor
    return min(a, b), max(a, b)


def divide(x, denominator):
    assert denominator > 0
    return x[0] // denominator, -(-x[1] // denominator)


def logarithm_series(w):
    """Enclose 2 atanh(w), for exact 0 <= w <= 1/3."""
    lower, upper = w
    assert 0 <= lower <= upper
    mask = SCALE - 1
    square_lower = (lower * lower) >> BITS
    square_upper = (upper * upper + mask) >> BITS
    total_lower = total_upper = 0
    for j in range(TERMS):
        denominator = 2 * j + 1
        total_lower += lower // denominator
        total_upper += (upper + denominator - 1) // denominator
        # Products of nonnegative intervals attain their bounds at matching endpoints.
        lower = (lower * square_lower) >> BITS
        upper = (upper * square_upper + mask) >> BITS
    # The omitted positive tail is bounded by one unit in the last place.
    return 2 * total_lower, 2 * total_upper + 1


# For 0 <= w <= 1/3, the omitted tail is at most
# 2*(1/3)^(2*TERMS+1) / ((2*TERMS+1)*(1-1/9)).
assert 18 * SCALE <= 8 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)
LOG_TWO = logarithm_series(ratio(1, 3))


@lru_cache(maxsize=16000)
def log_point(numerator):
    assert numerator > 0
    shift = numerator.bit_length() - 1
    mantissa_base = 1 << shift
    w = ratio(numerator - mantissa_base, numerator + mantissa_base)
    return add(logarithm_series(w), scale(LOG_TWO, shift - BITS))


def log_range(x):
    return log_point(x[0])[0], log_point(x[1])[1]


LOG_PRIOR = {k: sub(log_point(k * SCALE), log_point(9 * SCALE)) for k in range(1, 10)}


def profile(labels):
    """Count (fiber size, row plus column counts, membership) across labels and outputs."""
    result = Counter()
    for label in range(3):
        fiber = [x for x, a in zip(WORDS, labels) if a == label]
        if not fiber:
            continue
        for word in WORDS:
            overlap = sum((x[0] == word[0]) + (x[1] == word[1]) for x in fiber)
            result[len(fiber), overlap, int(word in fiber)] += 1
    return tuple(sorted(result.items()))


def is_dictator(labels):
    return len(set(labels)) == 3 and any(
        all(len({a for x, a in zip(WORDS, labels) if x[axis] == v}) == 1
            for v in range(3)) for axis in range(2)
    )


def quadratic_coefficient(labels):
    coefficient = Fraction()
    for label in range(3):
        fiber = [x for x, a in zip(WORDS, labels) if a == label]
        if not fiber:
            continue
        k = len(fiber)
        centered = [
            3 * sum((x[0] == y[0]) + (x[1] == y[1]) for x in fiber) - 2 * k
            for y in WORDS
        ]
        coefficient += Fraction(sum(a * a for a in centered), 81 * k)
    return coefficient


def boundary_coefficient(labels):
    edges = sum(labels[i] != labels[j] for i, x in enumerate(WORDS)
                for j, y in enumerate(WORDS)
                if (x[0] != y[0]) + (x[1] != y[1]) == 1)
    return Fraction(edges, 18)


def enumerate_differences():
    dictator = profile(DICTATOR)
    seen = set()
    dictators = 0
    for labels in product(range(3), repeat=9):
        current = profile(labels)
        is_projection = is_dictator(labels)
        assert (current == dictator) == is_projection
        if is_projection:
            dictators += 1
            continue
        assert quadratic_coefficient(labels) <= Fraction(5, 3)
        if all(labels.count(a) == 3 for a in range(3)):
            assert boundary_coefficient(labels) >= Fraction(11, 9)
        seen.add(current)
    assert dictators == 12 and len(seen) == 81
    differences = []
    for p in sorted(seen):
        signed_counts = Counter(dict(dictator))
        signed_counts.subtract(dict(p))
        differences.append(tuple((key, count) for key, count in sorted(signed_counts.items())
                                 if count))
    return differences


def posterior(term, rho):
    k, d, inside = term
    s = divide(sub(ONE, rho), 3)
    return add(add(scale(mul(s, s), k), scale(mul(s, rho), d)),
               scale(mul(rho, rho), inside))


def value_and_derivative(term, interval, center):
    k, d, inside = term
    center_u = posterior(term, (center, center))
    prior = ratio(k, 9)
    # phi_p(u)=u log(u/p)-u+p. The linear correction cancels in each profile.
    value = add(mul(center_u, sub(log_range(center_u), LOG_PRIOR[k])), sub(prior, center_u))
    u = posterior(term, interval)
    du = divide(add(scale(ONE, 3 * d - 2 * k),
                    scale(interval, 2 * (k - 3 * d + 9 * inside))), 9)
    derivative = mul(du, sub(log_range(u), LOG_PRIOR[k]))
    return value, derivative


def enclose_comparison(differences, left, right):
    center = (left + right) // 2
    radius = max(center - left, right - center)
    terms = {term for difference in differences for term, _ in difference}
    cache = {term: value_and_derivative(term, (left, right), center) for term in terms}
    margins = []
    for difference in differences:
        value, derivative = ZERO, ZERO
        for term, factor in difference:
            term_value, term_derivative = cache[term]
            value = add(value, scale(term_value, factor))
            derivative = add(derivative, scale(term_derivative, factor))
        slope = max(abs(derivative[0]), abs(derivative[1]))
        remainder = -(-(slope * radius) // SCALE)
        margins.append(value[0] - remainder)
    return min(margins)


def check_middle():
    differences = enumerate_differences()
    left = SCALE >> 13
    right = SCALE - 3 * (SCALE >> 25)
    tasks = [(left, right, 0)]
    leaves = 0
    max_depth = 0
    minimum = SCALE
    while tasks:
        a, b, depth = tasks.pop()
        margin = enclose_comparison(differences, a, b)
        if margin > 0:
            leaves += 1
            max_depth = max(max_depth, depth)
            minimum = min(minimum, margin)
            continue
        midpoint = (a + b) // 2
        assert a < midpoint < b and depth < 45, (a, b, depth, margin)
        tasks.append((a, midpoint, depth + 1))
        tasks.append((midpoint, b, depth + 1))
    print("19,683 functions: 12 dictators and 81 other posterior profiles.")
    print(f"{leaves} intervals, maximum bisection depth {max_depth}.")
    print(f"Smallest certified gap in nats: {minimum}/{9 * SCALE}.")


if __name__ == "__main__":
    check_middle()

