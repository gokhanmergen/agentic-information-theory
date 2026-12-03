"""Exact finite checks for the modular-intersection capacity argument."""

from itertools import combinations, product
from math import comb


def check_families():
    checks = 0
    for ground_size in range(4, 15):
        for layer in range(2, ground_size // 2 + 1):
            for modulus in range(2, layer + 1):
                block_count, remainder = divmod(layer, modulus)
                core_size = layer - modulus + 1
                core = set(range(core_size))
                stars = [
                    core.union(tail)
                    for tail in combinations(range(core_size, ground_size), modulus - 1)
                ]
                blocks = [
                    set(range(start, start + modulus))
                    for start in range(remainder, ground_size - modulus + 1, modulus)
                ]
                packings = [
                    set(range(remainder)).union(*chosen)
                    for chosen in combinations(blocks, block_count)
                ]
                assert len(stars) == comb(ground_size - core_size, modulus - 1)
                assert len(packings) == comb((ground_size - remainder) // modulus, block_count)
                for family, divisible in [(stars, False), (packings, True)]:
                    assert all(len(vertex) == layer for vertex in family)
                    for first, second in combinations(family, 2):
                        distance = layer - len(first & second)
                        assert distance > 0
                        assert (distance % modulus == 0) == divisible
                        checks += 1
    return checks


def check_progressions():
    determinants = 0
    periods = 0
    for modulus in range(2, 17):
        for layer in range(modulus, 97):
            for degree in range(layer // modulus):
                points = [layer - modulus * j for j in range(1, degree + 2)]
                # Forward differences of successive rows preserve the determinant.
                for row in range(degree + 1):
                    for column in range(row + 1):
                        value = sum(
                            (-1) ** (row - j) * comb(row, j) * comb(points[j], column)
                            for j in range(row + 1)
                        )
                        expected = (-modulus) ** row if row == column else 0
                        assert value == expected
                determinants += 1

                for prime in [2, 3, 5, 7, 11, 13]:
                    if modulus % prime:
                        continue
                    period = 1
                    while period <= degree:
                        period *= prime
                    j = max(1, period // prime)
                    assert 1 <= j <= layer // modulus
                    assert (modulus * j) % period == 0
                    for column in range(degree + 1):
                        assert (comb(layer, column) - comb(layer - modulus * j, column)) % prime == 0
                    periods += 1
    return determinants, periods


def check_alternating_rows():
    checks = 0
    for layer in range(1, 5):
        ground_size = 3 * layer
        for degree in range(layer + 1):
            core = set(range(layer - degree))
            markers = tuple(range(layer - degree, layer))
            indices = list(combinations(range(layer, ground_size), degree))
            columns = [core.union(index) for index in indices]
            for row_index, row_elements in enumerate(indices):
                signed_rows = []
                for selection in product((0, 1), repeat=degree):
                    added = [point if take else marker
                             for point, marker, take in zip(row_elements, markers, selection)]
                    signed_rows.append(((-1) ** (degree - sum(selection)), core.union(added)))
                for column_index, column in enumerate(columns):
                    signed_sizes = [(sign, len(vertex & column)) for sign, vertex in signed_rows]
                    for basis_degree in range(degree + 1):
                        value = sum(sign * comb(size, basis_degree) for sign, size in signed_sizes)
                        assert value == int(row_index == column_index and basis_degree == degree)
                        checks += 1
    return checks


if __name__ == "__main__":
    families = check_families()
    determinants, periods = check_progressions()
    rows = check_alternating_rows()
    print(f"PASS: {families:,} witness pairs, {determinants:,} progression determinants, "
          f"{periods:,} period witnesses, {rows:,} alternating-row entries")
