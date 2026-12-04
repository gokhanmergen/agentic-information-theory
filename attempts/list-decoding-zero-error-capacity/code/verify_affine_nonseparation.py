"""Exact checks for the affine-linear nonseparation bounds."""

from fractions import Fraction
from itertools import product
from math import comb


def log_bounds(x, terms=24):
    """Sum the atanh series for log(x) with a geometric remainder bound."""
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    remainder = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z**2))
    return partial - remainder, partial + remainder


def check_analytic_constants():
    t = Fraction(11, 50)
    p = (1 - 2 * t) / 3
    excess = Fraction(2, 3) * t**4 - p**4
    assert Fraction(2, 3) * t**2 - p**2 < 0
    assert 0 < Fraction(2, 3) * t**6 < excess

    upper_innovation = Fraction(1, 3) + excess
    log3_lower, log3_upper = log_bounds(Fraction(3))
    log2_lower, _ = log_bounds(Fraction(2))
    divergence_upper = (
        p * log_bounds(3 * p)[1] + (1 - p) * log_bounds(3 * (1 - p) / 2)[1]
    )
    assert divergence_upper > 0
    gain_lower = upper_innovation - p - divergence_upper / log3_lower
    assert gain_lower > 0
    assert upper_innovation * log3_upper < Fraction(301, 625) * (1 + gain_lower) * log2_lower


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def failure_mask(vectors, column):
    """Bit (s,a) tests the single-coordinate triple (0,a,s-a) directly."""
    symbols = [dot(v, column) for v in vectors]
    mask = 0
    for s in symbols:
        for a in symbols:
            mask = (mask << 1) | (len({0, a, (s - a) % 3}) < 3)
    return mask


def enumerate_numerators(dimension, max_length):
    vectors = list(product(range(3), repeat=dimension))
    basis = {tuple(int(i == j) for i in range(dimension)) for j in range(dimension)}
    extras = [
        v for v in vectors
        if next((a for a in v if a), 0) == 1 and v not in basis
    ]
    base_mask = (1 << (len(vectors) ** 2)) - 1
    for column in basis:
        base_mask &= failure_mask(vectors, column)
    masks = [failure_mask(vectors, v) for v in extras]

    minima = [len(vectors) ** 2] * (max_length + 1)
    counts = [0] * (max_length + 1)

    def visit(mask, length, start):
        numerator = mask.bit_count()
        if numerator < minima[length]:
            minima[length] = numerator
        counts[length] += 1
        if length < max_length:
            for index in range(start, len(masks)):
                visit(mask & masks[index], length + 1, index + 1)

    visit(base_mask, dimension, 0)
    for length in range(dimension, max_length + 1):
        assert counts[length] == comb(len(masks), length - dimension)
        yield length, minima[length], counts[length]


def check_small_dimension():
    target = Fraction(25, 81)
    target_power = target**4
    expected = {
        1: (7,),
        2: (49, 37, 25),
        3: (343, 259, 175, 139, 103),
        4: (2401, 1813, 1225, 925, 625, 517, 409, 349),
    }
    total = 0
    for dimension, expected_row in expected.items():
        max_length = dimension + len(expected_row) - 1
        size = 3**dimension
        repeat_floor = Fraction(3 * size - 2, size**2)
        assert repeat_floor**4 > target ** (max_length + 1)
        for length, numerator, count in enumerate_numerators(dimension, max_length):
            assert numerator == expected_row[length - dimension]
            assert Fraction(numerator, size**2) ** 4 >= target**length
            total += count
            print(f"dimension {dimension}, length {length}: {numerator=} over {count} choices")
    assert Fraction(expected[2][-1], 3**4) ** 4 == target_power
    assert Fraction(expected[4][4], 3**8) ** 4 == target**8
    print(f"Total basis-normalized column sets: {total}")


def check_random_overlap():
    forms = [v for v in product(range(3), repeat=2) if any(v)]
    success = [(s, a) for s, a in product(range(3), repeat=2) if s != 0 or a == 0]
    assert len(success) == 7
    profiles = [tuple(sum(dot(h, pair) == b for pair in success) for b in range(3)) for h in forms]
    assert set(profiles) == {(1, 3, 3), (3, 2, 2)}
    largest = max(Fraction(sum(a * b for a, b in zip(x, y)), 27)
                  for x, y in product(profiles, repeat=2))
    assert largest == Fraction(19, 27)
    assert largest / Fraction(7, 9) ** 2 == Fraction(57, 49) < Fraction(9, 7)


if __name__ == "__main__":
    check_analytic_constants()
    check_random_overlap()
    check_small_dimension()
    print("All exact checks passed.")
