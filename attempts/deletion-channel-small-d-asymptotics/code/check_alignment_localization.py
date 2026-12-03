"""Exact finite checks for the small-deletion alignment argument."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb


@cache
def kept_sets(length):
    return tuple(
        kept
        for size in range(length + 1)
        for kept in combinations(range(length), size)
    )


@cache
def groups(word):
    same_trace = defaultdict(list)
    for kept in kept_sets(len(word)):
        same_trace[tuple(word[i] for i in kept)].append(kept)
    return same_trace


def local_count(word, kept, start, stop):
    trace = tuple(word[i] for i in kept if start <= i < stop)
    return len(groups(word[start:stop])[trace])


def alignment_intervals(word, kept, alternatives):
    """Return the actual fixed ranks and intervals forced by mismatches."""
    length = len(word)
    fixed_ranks = set(range(len(kept)))
    intervals = {(i, i) for i in set(range(length)).difference(kept)}
    for other in alternatives:
        matching = [
            rank for rank in range(len(kept)) if kept[rank] == other[rank]
        ]
        fixed_ranks.intersection_update(matching)
        anchors = [-1, *(kept[rank] for rank in matching), length]
        matching = [-1, *matching, len(kept)]
        for index in range(len(anchors) - 1):
            if matching[index + 1] - matching[index] <= 1:
                continue
            start = anchors[index] + 1
            stop = anchors[index + 1]
            assert local_count(word, kept, start, stop) >= 2
            intervals.add((start, stop - 1))
    return {kept[rank] for rank in fixed_ranks}, intervals


def disjoint_length(intervals):
    remaining = set(intervals)
    total = 0
    while remaining:
        left, right = max(
            remaining, key=lambda interval: (interval[1] - interval[0], interval[0])
        )
        total += right - left + 1
        remaining = {
            (a, b) for a, b in remaining if b < left or a > right
        }
    return total


def check_embeddings(max_length):
    masks = factorizations = covers = 0
    for n in range(1, max_length + 1):
        for word in product(range(2), repeat=n):
            for alternatives in groups(word).values():
                for kept in alternatives:
                    masks += 1
                    fixed, intervals = alignment_intervals(word, kept, alternatives)
                    interior = set(range(1, n - 1))
                    for i in fixed & interior:
                        for start, stop in ((0, n), (0, n - 1), (1, n), (1, n - 1)):
                            count = local_count(word, kept, start, stop)
                            left = local_count(word, kept, start, i)
                            right = local_count(word, kept, i + 1, stop)
                            assert count == left * right
                            factorizations += 1
                    if n >= 2 and not (fixed & interior):
                        covered = {
                            i for left, right in intervals for i in range(left, right + 1)
                        }
                        assert interior <= covered
                        assert 3 * disjoint_length(intervals) >= n - 2
                        covers += 1
    return masks, factorizations, covers


def check_bit_equalities(max_length):
    pairs = 0
    for n in range(1, max_length + 1):
        words = tuple(product(range(2), repeat=n))
        equal = {
            (i, j): sum(1 << index for index, word in enumerate(words) if word[i] == word[j])
            for i, j in combinations(range(n), 2)
        }
        all_words = (1 << len(words)) - 1
        for size in range(n + 1):
            choices = tuple(combinations(range(n), size))
            for actual in choices:
                for other in choices:
                    edges = tuple(zip(actual, other))
                    if any(i == j for i, j in edges):
                        continue
                    compatible = all_words
                    for i, j in edges:
                        compatible &= equal[min(i, j), max(i, j)]
                    assert compatible.bit_count() == 1 << (n - size)
                    pairs += 1
    return pairs


def check_output_runs(max_length):
    cases = 0
    for denominator, masses in ((1, (1,)), (3, (1, 2)), (8, (3, 0, 5)), (11, (1, 2, 3, 5))):
        raw = (Fraction(0), *(Fraction(mass, denominator) for mass in masses))
        for d in (Fraction(0), Fraction(1, 10), Fraction(1, 3), Fraction(3, 4)):
            short = [
                sum(
                    raw[length] * comb(length, kept) * (1 - d) ** kept * d ** (length - kept)
                    for length in range(kept, len(raw))
                )
                for kept in range(max_length + 1)
            ]
            u = short[0]
            stop = 1 / (1 + u)
            positive = [Fraction(0), *(mass / (1 - u) for mass in short[1:])]

            # Sum the geometric mixture of independent positive lengths.
            mixture = [Fraction(0)] * (max_length + 1)
            convolution = [Fraction(1)] + [Fraction(0)] * max_length
            for count in range(1, max_length + 1):
                convolution = [
                    sum(convolution[length - j] * positive[j] for j in range(1, length + 1))
                    for length in range(max_length + 1)
                ]
                for length, mass in enumerate(convolution):
                    mixture[length] += stop * (1 - stop) ** (count - 1) * mass

            # Multiply the mixture by the proposed denominator in (1).
            for length in range(1, max_length + 1):
                coefficient = mixture[length] - u * sum(
                    short[j] * mixture[length - j] for j in range(length + 1)
                )
                assert coefficient == short[length]
                cases += 1
    return cases


def main():
    radius = Fraction(1, 10000)
    assert (1 + radius) / 2 < Fraction(71, 100) ** 2
    assert Fraction(81, 100) ** 2 < Fraction(2, 3)
    assert 1 + 2 * radius < Fraction(101, 100)
    assert Fraction(2121, 1980) ** 3 < Fraction(5, 4)
    assert Fraction(201, 200) * Fraction(99, 100) < 1
    assert 2 / (1 - Fraction(1, 200)) ** 2 < 3

    masks, factorizations, covers = check_embeddings(8)
    pairs = check_bit_equalities(8)
    coefficients = check_output_runs(8)
    print(f"{masks:,} masks, {factorizations:,} factorizations, {covers:,} interval covers")
    print(f"{pairs:,} equality counts, {coefficients:,} generating-function coefficients")
    print("Six rational constant checks passed.")


if __name__ == "__main__":
    main()
