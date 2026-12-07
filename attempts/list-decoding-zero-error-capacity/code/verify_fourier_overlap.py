"""Exact checks for the Fourier inequality with bounded short differences."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

from verify_short_differences import is_trifferent, log_bounds, shift


def reduced_log_bounds(x):
    """Enclose ln(x), x >= 1, by reducing to the interval [1, 2]."""
    doublings = 0
    while x > 2:
        x /= 2
        doublings += 1
    low, high = log_bounds(x)
    log_two_low, log_two_high = log_bounds(Fraction(2))
    return low + doublings * log_two_low, high + doublings * log_two_high


def entropy_nats_bounds(t):
    first_low, first_high = reduced_log_bounds(2 / t)
    second_low, second_high = reduced_log_bounds(1 / (1 - t))
    return (
        t * first_low + (1 - t) * second_low,
        t * first_high + (1 - t) * second_high,
    )


def mrrw_bounds(delta):
    radicand = 2 * delta * (1 - delta)
    scale = 10**12
    root_floor = isqrt(radicand.numerator * scale**2 // radicand.denominator)
    root_low = Fraction(root_floor, scale)
    root_high = Fraction(root_floor + 1, scale)
    assert root_low**2 <= radicand <= root_high**2
    arg_low = (2 - delta - 2 * root_high) / 3
    arg_high = (2 - delta - 2 * root_low) / 3
    assert 0 < arg_low <= arg_high <= Fraction(2, 3)
    log_three_low, log_three_high = log_bounds(Fraction(3))
    return (
        entropy_nats_bounds(arg_low)[0] / log_three_high,
        entropy_nats_bounds(arg_high)[1] / log_three_low,
    )


def check_constants():
    log_three_low, log_three_high = log_bounds(Fraction(3))
    log_two_low, log_two_high = log_bounds(Fraction(2))
    lo, hi = Fraction(2197029, 10**7), Fraction(2197034, 10**7)
    assert lo < mrrw_bounds(2 * lo)[0]
    assert hi > mrrw_bounds(2 * hi)[1]
    assert Fraction(348220, 10**6) < lo * log_three_low / log_two_high
    assert hi * log_three_high / log_two_low < Fraction(348222, 10**6)
    assert hi < Fraction(20, 91)

    rows = (
        (Fraction(1, 20), Fraction(9, 25), Fraction(7, 20), Fraction(3, 8),
         Fraction(571, 1000)),
        (Fraction(1, 100), Fraction(7, 25), Fraction(2, 5), Fraction(5, 8),
         Fraction(444, 1000)),
    )
    for defect, rate, delta, t, bits in rows:
        a_low, _ = reduced_log_bounds(3 / (1 + t + t**2))
        _, minus_log_t_high = reduced_log_bounds(1 / t)
        assert (rate + defect / log_three_high) * a_low > (
            2 * defect + delta * minus_log_t_high / 2
        )
        assert mrrw_bounds(delta)[1] < rate
        assert rate * log_three_high / log_two_low < bits
    assert Fraction(571, 1000) < log_three_low / log_two_high - 1


def subtract(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def weight(x):
    return sum(a != 0 for a in x)


def dot_mod_three(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def real_character_sum(coefficients, x):
    counts = [0, 0, 0]
    for xi, coefficient in coefficients.items():
        counts[dot_mod_three(xi, x)] += coefficient
    assert counts[1] == counts[2]
    return counts[0] - counts[1]


def witnesses(parent):
    n = len(parent[0])
    words = tuple(product(range(3), repeat=n))
    unit_words = tuple(word for word in words if weight(word) == 1)
    neighbors = {x: tuple(shift(x, e) for e in unit_words) for x in words}
    for radius in range(n + 1):
        # Use the indicator of the frequency ball. The minimum adjacency
        # ratio is an exact lower bound on any vertex in its support.
        ball = {word: 1 for word in words if weight(word) <= radius}
        eigenvalue_lower = min(sum(y in ball for y in neighbors[x]) for x in ball)
        convolution = {
            x: sum(subtract(y, x) in ball for y in ball)
            for x in words
        }
        adjacency = {
            x: sum(convolution[y] for y in neighbors[x])
            for x in words
        }
        g = {x: real_character_sum(ball, x)**2 for x in parent}
        for d in range(1, n + 1):
            c_times_three = eigenvalue_lower - 2 * n + 3 * d
            if c_times_three <= 0:
                continue
            three_f_coeffs = {
                x: adjacency[x] + (3 * d - 2 * n) * convolution[x]
                for x in words
            }
            assert all(
                three_f_coeffs[x] >= c_times_three * convolution[x] for x in words
            )
            three_f = {x: 3 * (d - weight(x)) * g[x] for x in parent}
            assert all(
                three_f[x] == real_character_sum(three_f_coeffs, x) for x in parent
            )
            assert sum(g.values()) >= len(parent) * len(ball)
            assert sum(three_f.values()) >= c_times_three * sum(g.values())
            yield (len(ball), d, c_times_three, g, three_f)


def check_parent(parent):
    checks = applicable = positive_overlap = 0
    test_witnesses = tuple(witnesses(parent))
    size = len(parent)
    for mask in range(1, 1 << size):
        code = [x for i, x in enumerate(parent) if (mask >> i) & 1]
        multiplicities = Counter(subtract(x, y) for x in code for y in code)
        rho = Fraction(len(code), size)
        trifferent = is_trifferent(code)
        for support_size, d, c_times_three, g, three_f in test_witnesses:
            eta = Fraction(max(
                (m for u, m in multiplicities.items() if 0 < weight(u) < d),
                default=0,
            ), size)
            actual = sum(multiplicities[u] * three_f[u] for u in parent)
            assert actual >= size * rho**2 * sum(three_f.values())
            denominator_times_three = c_times_three * rho**2 - 3 * d * eta
            if denominator_times_three > 0:
                assert len(code) * denominator_times_three <= 3 * d * rho**2 * support_size
                applicable += 1
                positive_overlap += eta > 0 and trifferent and support_size < 3**len(parent[0])
            checks += 1
    return checks, applicable, positive_overlap


def main():
    check_constants()
    messages = tuple(product(range(3), repeat=2))
    square = messages
    tetracode = tuple((a, b, (a + b) % 3, (a - b) % 3) for a, b in messages)
    repeated = tuple((a, b, b, b, b) for a, b in messages)
    checks, applicable, positive_overlap = (
        sum(values) for values in zip(*(check_parent(p) for p in (square, tetracode, repeated)))
    )
    assert positive_overlap > 0
    print("Rate and density comparisons certified with rational enclosures")
    print(f"{checks:,} finite comparisons, {applicable:,} applicable size bounds")
    print(f"{positive_overlap:,} trifferent cases with positive short overlap and proper support")


if __name__ == "__main__":
    main()
