"""Exact finite checks for the Gallager channel low-edit converse."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def check_single_edits():
    """Count the compatible locations under uniform inputs and fair pairs."""
    comparisons = 0
    for n in range(1, 9):
        words = tuple(product((0, 1), repeat=n))
        for source in range(n):
            deletions = [0] * n
            replacements = [0] * n
            for x in words:
                y = x[:source] + x[source + 1 :]
                for candidate in range(n):
                    deletions[candidate] += (
                        x[:candidate] + x[candidate + 1 :] == y
                    )
                for pair in product((0, 1), repeat=2):
                    y = x[:source] + pair + x[source + 1 :]
                    for candidate in range(n):
                        replacements[candidate] += (
                            y[:candidate] == x[:candidate]
                            and y[candidate + 2 :] == x[candidate + 1 :]
                        )
            for candidate in range(n):
                expected = Fraction(1, 2 ** abs(candidate - source))
                assert Fraction(deletions[candidate], 2**n) == expected
                assert Fraction(replacements[candidate], 2 ** (n + 2)) == expected
                comparisons += 2
    return comparisons


def leaf_partition(mask, start, stop, depth=0):
    """Return each leaf's interval, depth, and edit type."""
    edits = [edit for edit in mask[start:stop] if edit]
    if len(edits) < 2:
        return ((start, stop, depth, edits[0] if edits else 0),)
    middle = (start + stop) // 2
    return leaf_partition(mask, start, middle, depth + 1) + leaf_partition(
        mask, middle, stop, depth + 1
    )


def check_partitions():
    """Verify the compatible fibers and the conditional depth identity."""
    mask_count = 0
    depth_comparisons = 0
    for n in (1, 2, 4, 8):
        fibers = Counter()
        weights = ((6, 1, 1), (4, 2, 1), (1, 3, 4))
        depth_totals = [[0] * n for _ in weights]
        for mask in product((0, 1, 2), repeat=n):
            mask_count += 1
            leaves = leaf_partition(mask, 0, n)
            fibers[leaves] += 1
            for start, stop, depth, edit in leaves:
                if edit:
                    position = next(i for i in range(start, stop) if mask[i])
                    for totals, mixture in zip(depth_totals, weights):
                        totals[position] += depth * prod(mixture[t] for t in mask)

        for leaves, count in fibers.items():
            assert count == prod(stop - start for start, stop, _, edit in leaves if edit)

        for mixture, totals in zip(weights, depth_totals):
            scale = sum(mixture)
            edit_probability = Fraction(mixture[1] + mixture[2], scale)
            no_edit = 1 - edit_probability
            predicted = sum(
                1 - no_edit ** (n // (2**j) - 1)
                for j in range(n.bit_length() - 1)
            )
            for total in totals:
                joint = Fraction(total, scale**n)
                assert joint / edit_probability == predicted
                depth_comparisons += 1
    return mask_count, depth_comparisons


if __name__ == "__main__":
    comparisons = check_single_edits()
    mask_count, depths = check_partitions()
    print(f"{comparisons} compatibility comparisons passed")
    print(f"{mask_count} masks and {depths} depth comparisons passed")
