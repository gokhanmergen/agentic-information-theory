"""Exact finite checks for the hierarchical orbital-code converse."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod


def pair_levels(degrees):
    """List the unordered leaf pairs that first meet at each level."""
    size = prod(degrees)
    previous_size = 1
    levels = []
    for degree in degrees:
        block_size = previous_size * degree
        levels.append([
            (i, j)
            for i, j in combinations(range(size), 2)
            if i // block_size == j // block_size
            and i // previous_size != j // previous_size
        ])
        previous_size = block_size
    return levels


def sums(word, levels):
    return tuple(
        sum(1 if (word >> i) % 2 == (word >> j) % 2 else -1 for i, j in pairs)
        for pairs in levels
    )


def swap_child_blocks(word, first, second, width):
    mask = (1 << width) - 1
    differing = ((word >> first) ^ (word >> second)) & mask
    return word ^ (differing << first) ^ (differing << second)


def check_pair_statistics():
    checks = 0
    for degrees in [(2,), (3,), (2, 2), (2, 3), (3, 2), (2, 2, 2)]:
        size = prod(degrees)
        levels = pair_levels(degrees)
        words = range(1 << size)
        statistics = [sums(word, levels) for word in words]
        width = 1
        for degree in degrees:
            for base in range(0, size, width * degree):
                for child in range(degree - 1):
                    first = base + child * width
                    for word in words:
                        peer = swap_child_blocks(word, first, first + width, width)
                        assert statistics[word] == statistics[peer]
                        checks += 1
            width *= degree

        for i, j in product(range(len(degrees)), repeat=2):
            assert sum(values[i] for values in statistics) == 0
            same_pair_count = len(levels[i]) if i == j else 0
            assert sum(a[i] * a[j] for a in statistics) == len(words) * same_pair_count
            checks += 2
            for denominator in [3, 4, 7]:
                # BSC(1/denominator) weights, with the common denominator omitted.
                masses = [(denominator - 1) ** (size - z.bit_count()) for z in words]
                cross = sum(
                    masses[x ^ y] * statistics[x][i] * statistics[y][j]
                    for x, y in product(words, repeat=2)
                )
                expected = (
                    len(words) * same_pair_count
                    * (denominator - 2) ** 2 * denominator ** (size - 2)
                )
                assert cross == expected
                checks += 1
    return checks


def check_conditioned_reference():
    width = 4
    size = 2 * width
    mask = (1 << width) - 1
    words = range(1 << size)
    local_words = range(1 << width)

    def generators(word):
        for first in range(0, width, 2):
            swapped = swap_child_blocks(word, first, first + 1, 1)
            yield swap_child_blocks(swapped, first + width, first + width + 1, 1)
        yield swap_child_blocks(word, 0, width, width)

    orbit = {0b0001_1010}
    pending = list(orbit)
    while pending:
        for word in generators(pending.pop()):
            if word not in orbit:
                orbit.add(word)
                pending.append(word)

    def blocks(word):
        return word & mask, word >> width

    def label(word):
        return tuple(x.bit_count() for x in blocks(word))

    checks = 0
    assignments = {label(x) for x in orbit}
    assert len(assignments) == 2
    checks += 1

    for denominator in [3, 4, 7]:
        local_mass = [
            Fraction((denominator - 1) ** (width - distance), denominator ** width)
            for distance in range(width + 1)
        ]
        inputs = defaultdict(list)
        for x in orbit:
            for i, block in enumerate(blocks(x)):
                inputs[i, block.bit_count()].append(block)
        references = {
            key: [
                sum(local_mass[(y ^ x).bit_count()] for x in values) / len(values)
                for y in local_words
            ]
            for key, values in inputs.items()
        }

        def conditional(assignment, y):
            return prod(
                references[i, weight][block]
                for i, (weight, block) in enumerate(zip(assignment, blocks(y)))
            )

        reference = [
            sum(conditional(assignment, y) for assignment in assignments) / len(assignments)
            for y in words
        ]
        assert sum(reference) == 1
        checks += 1
        row_ratio_laws = []
        for x in orbit:
            ratio_law = defaultdict(Fraction)
            for y in words:
                row = prod(
                    local_mass[(x_block ^ y_block).bit_count()]
                    for x_block, y_block in zip(blocks(x), blocks(y))
                )
                selected = conditional(label(x), y)
                assert row / reference[y] <= len(assignments) * row / selected
                ratio_law[row / selected] += row
                checks += 1
            row_ratio_laws.append(ratio_law)
        assert all(law == row_ratio_laws[0] for law in row_ratio_laws)
        checks += 1
    return checks


if __name__ == "__main__":
    pair_checks = check_pair_statistics()
    reference_checks = check_conditioned_reference()
    print(f"{pair_checks} pair-statistic checks, {reference_checks} reference-law checks")
