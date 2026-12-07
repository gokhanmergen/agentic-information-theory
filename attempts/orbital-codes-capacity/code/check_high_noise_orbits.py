"""Exact finite checks for the high-noise abelian orbit argument."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def overlap(first, second):
    return sum(a * b for a, b in zip(first, second))


def low_degree_energies(words):
    size = len(words[0])
    return [
        sum(
            Fraction(sum(prod(word[i] for i in indices) for word in words), len(words)) ** 2
            for indices in combinations(range(size), degree)
        )
        for degree in (1, 2, 3)
    ]


def check_small_cyclic_blocks():
    checked = 0
    for size in range(1, 9):
        for seed in product((-1, 1), repeat=size):
            words = [seed[i:] + seed[:i] for i in range(size)]
            correlations = [overlap(seed, word) for word in words]
            first, second, third = low_degree_energies(words)
            assert first == Fraction(sum(correlations), size)
            assert size + 2 * second == Fraction(sum(c * c for c in correlations), size)
            assert (3 * size - 2) * first + 6 * third == Fraction(
                sum(c**3 for c in correlations), size
            )
            assert (3 * size - 2) * first + 2 * size * second + 6 * third >= size**2
            squared_retention = Fraction(1, 2 * size)
            energy = (
                squared_retention * first
                + squared_retention**2 * second
                + squared_retention**3 * third
            )
            assert energy >= size**2 * squared_retention**3 / 6
            assert energy >= squared_retention**2 / 8
            if sum(seed) == 0:
                assert second >= 2 * (1 - Fraction(1, size))
            checked += 1
    return checked


def sidelnikov_shifts(prime):
    squares = {x * x % prime for x in range(prime)}
    alphabet = {x: 1 if (x + 1) % prime in squares else -1 for x in range(1, prime)}
    return [
        tuple(alphabet[g * x % prime] for x in range(1, prime))
        for g in range(1, prime)
    ]


def squared_norm_from_overlaps(correlations, squared_retention):
    size = len(correlations)
    return sum(
        (1 + squared_retention) ** ((size + c) // 2)
        * (1 - squared_retention) ** ((size - c) // 2)
        for c in correlations
    ) / size - 1


def squared_norm_from_density(words, denominator):
    size = len(words[0])
    density_denominator = len(words) * denominator**size
    total = 0
    for y in product((-1, 1), repeat=size):
        numerator = 0
        for word in words:
            matches = (size + overlap(word, y)) // 2
            numerator += (denominator + 1) ** matches * (denominator - 1) ** (size - matches)
        total += (numerator - density_denominator) ** 2
    return Fraction(total, 2**size * density_denominator**2)


def check_sidelnikov_blocks():
    primes = (7, 11, 19, 31, 43, 67, 127, 251)
    for prime in primes:
        words = sidelnikov_shifts(prime)
        size = len(words)
        correlations = [overlap(words[0], word) for word in words]
        assert sum(words[0]) == 0
        assert len(set(words)) == size
        assert correlations[0] == size
        assert all(c in (-2, 2) for c in correlations[1:])
        assert sum(correlations[1:]) == -size
        second = Fraction(sum(c * c for c in correlations[1:]), 2 * size)
        third = Fraction(sum(c**3 for c in correlations), 6 * size)
        assert second == 2 * (1 - Fraction(1, size))
        assert third == Fraction(size**2 - 4, 6)
        for squared_retention in (Fraction(1, 2 * size), Fraction(1, size)):
            exact = squared_norm_from_overlaps(correlations, squared_retention)
            expected = (
                second * squared_retention**2
                + Fraction(comb(size, 3), size) * squared_retention**3
            )
            # Off-diagonal polynomial remainder and diagonal Taylor tail.
            bound = 15 * size * squared_retention**3 + size**3 * squared_retention**4 / 6
            assert abs(exact - expected) <= bound
        if prime <= 11:
            for denominator in (5, 9):
                assert squared_norm_from_overlaps(
                    correlations, Fraction(1, denominator**2)
                ) == squared_norm_from_density(words, denominator)
    return len(primes)


if __name__ == "__main__":
    print(f"Checked exact moments and bounds for {check_small_cyclic_blocks()} cyclic seeds.")
    print(f"Checked exact Sidelnikov coefficients and norm bounds at {check_sidelnikov_blocks()} primes.")
