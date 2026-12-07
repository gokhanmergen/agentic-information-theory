#!/usr/bin/env python3
"""Exact finite checks for the projective antiflag clique-cover bounds."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random


def check_tournaments():
    checked = 0
    for size in range(1, 7):
        edges = tuple(combinations(range(size), 2))
        values = [Fraction(5 * (size - j), 5 + 2 * j) for j in range(size + 1)]
        target = sum(values[1:])
        for orientations in product((0, 1), repeat=len(edges)):
            missing = [1] * size
            for edge, choice in zip(edges, orientations):
                missing[edge[choice]] += 1
            assert sum(values[j] for j in missing) <= target
            checked += 1
    return checked


def check_projective_incidence():
    rng = Random(20261207)
    checked = 0
    for rank, prime in ((3, 2), (3, 3), (3, 5), (4, 2), (4, 3), (5, 2)):
        points = [
            (0,) * leading + (1,) + tail
            for leading in range(rank)
            for tail in product(range(prime), repeat=rank - leading - 1)
        ]
        hyperplanes = [
            sum(
                1 << index
                for index, point in enumerate(points)
                if sum(x * y for x, y in zip(point, normal)) % prime == 0
            )
            for normal in points
        ]
        count = (prime**rank - 1) // (prime - 1)
        size = (prime ** (rank - 1) - 1) // (prime - 1)
        intersection = (prime ** (rank - 2) - 1) // (prime - 1)
        assert len(set(hyperplanes)) == count
        assert all(mask.bit_count() == size for mask in hyperplanes)
        for first, second in combinations(hyperplanes, 2):
            assert (first & second).bit_count() == intersection
            checked += 1
        for subset_size in range(1, count + 1):
            for _ in range(4):
                union = 0
                for mask in rng.sample(hyperplanes, subset_size):
                    union |= mask
                assert union.bit_count() * (size + (subset_size - 1) * intersection) >= (
                    subset_size * size**2
                )
                checked += 1
    return checked


def binary_multiply(left, right, order, modulus):
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left & order:
            left ^= modulus
    return result


def check_even_arcs():
    checked = 0
    for exponent, modulus in enumerate((0b11, 0b111, 0b1011, 0b10011, 0b100101), 1):
        order = 1 << exponent
        products = [
            [binary_multiply(x, y, order, modulus) for y in range(order)]
            for x in range(order)
        ]
        assert all(len(set(row)) == order for row in products[1:])
        constant = next(c for c in range(order) if all(
            products[t][t] ^ t ^ c for t in range(order)
        ))
        norm = {
            (x, y): products[x][x] ^ products[x][y] ^ products[constant][products[y][y]]
            for x, y in product(range(order), repeat=2)
        }
        assert sum(value == 0 for value in norm.values()) == 1
        total = 0
        for stage in range(exponent + 1):
            degree = 1 << stage
            arc = {point for point, value in norm.items() if value < degree}
            assert len(arc) == 1 + (order + 1) * (degree - 1)
            lines = [
                [(x, products[slope][x] ^ intercept) for x in range(order)]
                for slope, intercept in product(range(order), repeat=2)
            ]
            lines.extend([[(x, y) for y in range(order)] for x in range(order)])
            lines.append([])  # The line at infinity has no affine points.
            disjoint = 0
            for line in lines:
                intersection = sum(point in arc for point in line)
                assert intersection in (0, degree)
                disjoint += intersection == 0
                checked += 1
            assert disjoint * degree == order * (order + 1 - degree)
            shell_size = 1 if stage == 0 else (order + 1) * (degree // 2)
            total += shell_size * disjoint
        assert total == order**2 + order * (order + 1) * (
            exponent * (order + 1) - 2 * order + 2
        ) // 2
    return checked


def polynomial_remainder(dividend, divisor, prime):
    remainder = list(dividend)
    inverse = pow(divisor[-1], -1, prime)
    while len(remainder) >= len(divisor):
        scale = remainder[-1] * inverse % prime
        offset = len(remainder) - len(divisor)
        for index, coefficient in enumerate(divisor):
            remainder[offset + index] = (remainder[offset + index] - scale * coefficient) % prime
        while remainder and not remainder[-1]:
            remainder.pop()
    return tuple(remainder)


def coprime_polynomials(first, second, prime):
    while second:
        first, second = second, polynomial_remainder(first, second, prime)
    return len(first) == 1


def coefficient_product(first, second, prime):
    coefficients = [0] * (len(first) + len(second) - 1)
    for i, left in enumerate(first):
        for j, right in enumerate(second):
            coefficients[i + j] = (coefficients[i + j] + left * right) % prime
    return tuple(coefficients)


def check_affine_boxes():
    rng = Random(20261207)
    checked = 0
    cases = (
        (2, 3, 1, 1), (3, 3, 1, 1), (5, 5, 2, 1), (7, 4, 2, 1),
        (257, 1, 0, 32), (521, 1, 0, 32), (521, 1, 0, 64), (257, 2, 1, 32),
        (257, 3, 1, 32),
    )
    for prime, exponent, digit, width in cases:
        direction_degree = exponent - 1 - digit
        limit = 1 if width == 1 else prime // (4 * width)
        leading_pairs = [
            (a, b) for a, b in product(range(1, limit + 1), repeat=2) if gcd(a, b) == 1
        ]
        tails = tuple(product(range(prime), repeat=direction_degree))
        directions = []
        for a, b in leading_pairs:
            coprime_count = 0
            for tail_a, tail_b in product(tails, repeat=2):
                first, second = tail_a + (a,), tail_b + (b,)
                if coprime_polynomials(first, second, prime):
                    directions.append((first, second))
                    coprime_count += 1
                checked += 1
            expected = len(tails)**2
            if direction_degree:
                expected -= expected // prime
            assert coprime_count == expected

        if len(directions) <= 90:
            pairs = combinations(directions, 2)
        else:
            pairs = (rng.sample(directions, 2) for _ in range(4000))
        for (u, v), (u_next, v_next) in pairs:
            assert coefficient_product(u, v_next, prime) != coefficient_product(u_next, v, prime)
            checked += 1

        sample_size = min(len(directions), max(16, 4000 // width**2))
        for u, v in rng.sample(directions, sample_size):
            for top_x, top_y in product(range(width), repeat=2):
                x = tuple(rng.randrange(prime) for _ in range(digit)) + (top_x,)
                y = tuple(rng.randrange(prime) for _ in range(digit)) + (top_y,)
                first = coefficient_product(u, x, prime)
                second = coefficient_product(v, y, prime)
                assert len(first) == len(second) == exponent
                top = first[-1] + second[-1]
                assert top == u[-1] * top_x + v[-1] * top_y
                assert top <= 2 * limit * (width - 1) < prime
                checked += 1
    return checked


def main():
    checks = {
        "tournament score": check_tournaments(),
        "projective incidence": check_projective_incidence(),
        "even-field arc": check_even_arcs(),
        "affine box": check_affine_boxes(),
    }
    for name, count in checks.items():
        print(f"{name}: {count:,} checks")
    print(f"Passed {sum(checks.values()):,} exact finite checks")


if __name__ == "__main__":
    main()
