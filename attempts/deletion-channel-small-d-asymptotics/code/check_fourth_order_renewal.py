"""Exact finite checks for the fourth-order renewal improvement."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product


@cache
def deletion_masks(length, count):
    return tuple(combinations(range(length), count))


def trace(word, deleted):
    return tuple(bit for index, bit in enumerate(word) if index not in deleted)


def embedding_count(word, deleted):
    target = trace(word, deleted)
    return sum(
        trace(word, mask) == target
        for mask in deletion_masks(len(word), len(deleted))
    )


def check_anchor_word(word):
    anchors = [
        i for i in range(2, len(word) - 2)
        if all(word[i + offset] != word[i] for offset in (-2, -1, 1, 2))
    ]
    if not anchors:
        return 0, 0

    rank_checks = pair_checks = 0
    groups = []
    for count in range(3):
        by_trace = defaultdict(list)
        for mask in deletion_masks(len(word), count):
            by_trace[trace(word, mask)].append(mask)
        for masks in by_trace.values():
            for mask in masks:
                survivors = tuple(i for i in range(len(word)) if i not in mask)
                for anchor in anchors:
                    if anchor in mask:
                        continue
                    rank = survivors.index(anchor)
                    for alternate in masks:
                        alternate_survivors = tuple(
                            i for i in range(len(word)) if i not in alternate
                        )
                        assert alternate_survivors[rank] == anchor
                        rank_checks += 1
        groups.append(by_trace)

    for left, right in deletion_masks(len(word), 2):
        pair_count = len(groups[2][trace(word, (left, right))])
        left_count = len(groups[1][trace(word, (left,))])
        right_count = len(groups[1][trace(word, (right,))])
        if any(left < anchor < right for anchor in anchors):
            assert pair_count == left_count * right_count
        start = max((anchor + 1 for anchor in anchors if anchor < left), default=0)
        stop = min((anchor for anchor in anchors if anchor > right), default=len(word))
        if (start, stop) != (0, len(word)):
            clipped = word[start:stop]
            shifted = (left - start, right - start)
            assert pair_count == embedding_count(clipped, shifted)
            assert left_count == embedding_count(clipped, shifted[:1])
            assert right_count == embedding_count(clipped, shifted[1:])
        pair_checks += 1
    return rank_checks, pair_checks


def check_anchors(max_length):
    rank_total = pair_total = 0
    long_examples = (
        (0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0),
        (1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1),
    )
    for length in range(1, max_length + 1):
        for word in product(range(2), repeat=length):
            rank_checks, pair_checks = check_anchor_word(word)
            rank_total += rank_checks
            pair_total += pair_checks
    for word in long_examples:
        rank_checks, pair_checks = check_anchor_word(word)
        rank_total += rank_checks
        pair_total += pair_checks
    return rank_total, pair_total


def geometric_mass(index):
    return Fraction(1, 2 ** index)


def check_output_derivative(max_length):
    """Compare B against one lost bit or one fully lost singleton run."""
    checks = 0
    for support in range(2, 10):
        for weight in (-7, -1, 1, 11):
            scores = {1: -Fraction(weight, 2 ** (support - 1)), support: Fraction(weight)}
            def score(index):
                return scores.get(index, Fraction(0))

            assert sum(
                geometric_mass(index) * value for index, value in scores.items()
            ) == 0

            for length in range(1, max_length + 1):
                # A full run either loses one bit or remains unchanged.
                thinned = (
                    (length + 1)
                    * geometric_mass(length + 1)
                    * score(length + 1)
                    - length * geometric_mass(length) * score(length)
                )
                # A deleted singleton between surviving neighbors merges them.
                merged = sum(
                    geometric_mass(1)
                    * geometric_mass(left)
                    * geometric_mass(length - left)
                    * (score(1) + score(left) + score(length - left))
                    for left in range(1, length)
                )
                expected = (
                    Fraction(length + 1, 2) * score(length + 1)
                    - length * score(length)
                    + Fraction(length - 1, 2) * score(1)
                    + sum(score(index) for index in range(1, length))
                )
                assert thinned + merged == geometric_mass(length) * expected
                checks += 1
    return checks


if __name__ == "__main__":
    ranks, pairs = check_anchors(10)
    coefficients = check_output_derivative(30)
    print(f"{ranks:,} rank checks, {pairs:,} pair checks, {coefficients:,} output coefficients")
