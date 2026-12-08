#!/usr/bin/env python3
"""Exact finite checks for the varying Hamming-radius redundancy proof."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import factorial, isqrt, prod


def compositions(n, m):
    for cuts in combinations(range(n + m - 1), m - 1):
        endpoints = (-1, *cuts, n + m - 1)
        yield tuple(right - left - 1 for left, right in zip(endpoints, endpoints[1:]))


def entropy_power(counts):
    n = sum(counts)
    return Fraction(n**n, prod(count**count for count in counts))


def distortion_power(n, m, radius):
    if radius == 0:
        return Fraction(1)
    return Fraction(n, n - radius) ** (n - radius) * Fraction(
        n * (m - 1), radius
    ) ** radius


def weight(counts, scale):
    n, m = sum(counts), len(counts)
    return 1 + scale * max(abs(Fraction(count, n) - Fraction(1, m)) for count in counts)


def type_distance_histogram(center, radius):
    """Count words by distance and type via independent one-position updates."""
    m = len(center)
    histogram = {(0, (0,) * m): 1}
    for center_letter, number in enumerate(center):
        for _ in range(number):
            updated = defaultdict(int)
            for (distance, counts), multiplicity in histogram.items():
                for letter in range(m):
                    new_distance = distance + (letter != center_letter)
                    if new_distance <= radius:
                        new_counts = counts[:letter] + (counts[letter] + 1,) + counts[letter + 1:]
                        updated[new_distance, new_counts] += multiplicity
            histogram = updated
    return histogram


def brute_histogram(center, radius):
    """Independent enumeration for the smallest blocks."""
    m = len(center)
    fixed_word = tuple(letter for letter, count in enumerate(center) for _ in range(count))
    counts = defaultdict(int)
    for word in product(range(m), repeat=sum(center)):
        distance = sum(x != y for x, y in zip(word, fixed_word))
        if distance <= radius:
            counts[distance, tuple(word.count(letter) for letter in range(m))] += 1
    return counts


def check_slabs_and_coverage():
    compared = slab_checks = coverage_checks = 0
    largest_slab = Fraction(0)
    weakest_coverage_squared = None
    for m, n_max in ((2, 20), (3, 13), (4, 10)):
        for n in range(m, n_max + 1):
            max_radius = n // 3
            histogram_by_counts = {}
            for center in compositions(n, m):
                if tuple(sorted(center)) != center:
                    continue
                histogram = type_distance_histogram(center, max_radius)
                histogram_by_counts[center] = histogram
                if n <= 6:
                    assert histogram == brute_histogram(center, max_radius)
                    compared += 1
                for radius in range(max_radius + 1):
                    scale = isqrt(radius) + 1
                    slabs = defaultdict(Fraction)
                    for (distance, counts), multiplicity in histogram.items():
                        if distance > radius or min(counts) * 4 * m < n:
                            continue
                        ent = entropy_power(counts)
                        slab = (ent.numerator // ent.denominator).bit_length() - 1
                        slabs[slab] += weight(counts, scale) * multiplicity
                    reference = distortion_power(n, m, radius)
                    for total in slabs.values():
                        ratio = scale * total / reference
                        assert ratio <= 4
                        largest_slab = max(largest_slab, ratio)
                        slab_checks += 1
            for p, histogram in histogram_by_counts.items():
                if min(p) * 2 * m < n:
                    continue
                n_hp = entropy_power(p)
                for radius in range(max_radius + 1):
                    if Fraction(min(p), n) < Fraction(radius, n * (m - 1)) + Fraction(1, 8 * m):
                        continue
                    scale = isqrt(radius) + 1
                    a = 1 - Fraction(m * radius, n * (m - 1))
                    b_count = Fraction(radius, m - 1)
                    q_star = tuple((count - b_count) / a for count in p)
                    mass = Fraction(0)
                    for (distance, q), multiplicity in histogram.items():
                        if distance != radius or max(abs(count - center) for count, center
                                                     in zip(q, q_star)) > 4 * m * scale:
                            continue
                        p_bar = tuple(b_count + a * count for count in q)
                        # Raise the entropy-power ratio to a common denominator
                        # to compute it exactly even when the coordinates are rational.
                        denominator = a.denominator * b_count.denominator
                        scaled = tuple(int(denominator * count) for count in p_bar)
                        assert sum(scaled) == denominator * n
                        ratio = entropy_power(scaled) / n_hp**denominator
                        if not (Fraction(1, 2) ** (6 * denominator) <= ratio
                                <= 2 ** (6 * denominator)):
                            continue
                        mass += Fraction(multiplicity * prod(factorial(count) for count in q),
                                         factorial(n))
                    normalized = mass * n_hp * scale * weight(p, scale) / distortion_power(n, m, radius)
                    scaled_squared = normalized**2 / n ** (m - 1)
                    assert scaled_squared >= Fraction(1, 4096)
                    if weakest_coverage_squared is None or scaled_squared < weakest_coverage_squared:
                        weakest_coverage_squared = scaled_squared
                    coverage_checks += 1
    return compared, slab_checks, coverage_checks, largest_slab, weakest_coverage_squared


def check_integer_completion():
    checks = 0
    for m in range(2, 6):
        last = m - 1
        free = [(i, j) for i in range(m) for j in range(m)
                if i != j and j != last and (i, j) != (last, 0)]
        assert len(free) == m * (m - 1) - m
        for radius in (499, 1600, 5000, 10001):
            for n in (8 * radius, 100 * radius, radius**2):
                counts = [n * (m + i) // (m * m + m * (m - 1) // 2) for i in range(m)]
                counts[-1] += n - sum(counts)
                a = 1 - Fraction(m * radius, n * (m - 1))
                b_count = Fraction(radius, m - 1)
                q_star = [(count - b_count) / a for count in counts]
                for shifts in product((-2, 0, 2), repeat=last):
                    q = [int(q_star[i]) + shifts[i] for i in range(last)]
                    q[0] += (sum(counts[:-1]) - sum(q) - radius) % 2
                    q.append(n - sum(q))
                    delta = [x - y for x, y in zip(counts, q)]
                    for offset in (-2, 0, 2):
                        matrix = [[0] * m for _ in range(m)]
                        for i, j in free:
                            reference = q_star[j] * b_count / n
                            matrix[i][j] = 2 * int(reference / 2) + offset
                        free_total = sum(map(sum, matrix))
                        net = [sum(row) - sum(col) for row, col in zip(matrix, zip(*matrix))]
                        numerator = radius - free_total - sum(delta[i] - net[i] for i in range(last))
                        assert numerator % 2 == 0
                        matrix[last][0] = numerator // 2
                        for i in range(last):
                            matrix[i][last] = delta[i] - net[i] + (matrix[last][0] if i == 0 else 0)
                        for i in range(m):
                            matrix[i][i] = q[i] - sum(row[i] for row in matrix)
                        assert min(map(min, matrix)) > 0
                        assert list(map(sum, matrix)) == counts
                        assert list(map(sum, zip(*matrix))) == q
                        assert n - sum(matrix[i][i] for i in range(m)) == radius
                        checks += 1
    return checks


if __name__ == "__main__":
    compared, slabs, coverage, largest, weakest = check_slabs_and_coverage()
    print(f"{compared} brute-force histogram comparisons, {slabs} weighted slab checks,"
          f" {coverage} coverage checks, {check_integer_completion()} lattice completions")
    print(f"Maximum scaled slab weight is {largest}.")
    print(f"Minimum squared normalized coverage is between"
          f" {int(10_000 * weakest)}/10000 and {int(10_000 * weakest) + 1}/10000.")
