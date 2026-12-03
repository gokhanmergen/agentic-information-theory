"""Exact finite checks for the 2026-12-03 binary linear 3-LDC attempt."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod


def check_covers():
    cases = 0
    basis = (1, 2, 4)
    for n in range(1, 7):
        for columns in combinations_with_replacement(range(8), n):
            counts = Counter(columns)
            counts[0] += n
            total_cover = 0
            for target in basis:
                size = sum(
                    min(counts[v], counts[v ^ target])
                    for v in range(8)
                    if v < (v ^ target)
                )
                pairs = [
                    (i, j)
                    for i, j in combinations(range(n), 2)
                    if columns[i] ^ columns[j] == target
                ]
                singles = [i for i, v in enumerate(columns) if v == target]
                legal_covers = (
                    mask.bit_count()
                    for mask in range(1 << n)
                    if all(mask & (1 << i) for i in singles)
                    and all(mask & ((1 << i) | (1 << j)) for i, j in pairs)
                )
                assert size == min(legal_covers)
                total_cover += size
            entropy_denominator = prod(count**count for count in counts.values())
            assert (1 << (2 * total_cover)) * entropy_denominator <= (2 * n) ** (2 * n)
            cases += 1
    return cases


def success_curve(density, core):
    triple = core**2 + 3 * (density - core) ** 2
    return 1 - 3 * density + 6 * density**2 - 4 * triple


def check_moments():
    cases = 0
    for dimension in range(3, 7):
        alphabet = range(1 << dimension)
        core = Fraction(1, len(alphabet))
        for weight in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1)):
            probabilities = [Fraction(1), weight] + [Fraction(0)] * (len(alphabet) - 2)
            density = core * (1 + weight)
            mismatch = sum(
                (1 - prod(1 - 2 * probabilities[z] for z in (a, b, a ^ b))) / 2
                for a, b in product(alphabet, repeat=2)
            ) / len(alphabet) ** 2
            assert 1 - mismatch == success_curve(density, core)
            iid_success = 1 - 3 * density + 6 * density**2 - 4 * density**3
            assert 1 - mismatch < iid_success
            cases += len(alphabet) ** 2
    return cases


def check_additive_extremum():
    cases = 0
    for dimension in range(1, 5):
        alphabet = range(1 << dimension)
        for size in range(1, len(alphabet) + 1):
            core = 1 << (size.bit_length() - 1)
            expected = core**2 + 3 * (size - core)**2
            maximum = 0
            for members in combinations(alphabet, size):
                subset = set(members)
                triples = sum((a ^ b) in subset for a in members for b in members)
                maximum = max(maximum, triples)
                cases += 1
            assert maximum == expected
    return cases


def flip_outcomes(image, weight):
    if image == 0:
        return ((1, weight.denominator),)
    if image == 1:
        return ((0, weight.denominator - weight.numerator), (1, weight.numerator))
    return ((0, weight.denominator),)


def signed_word_masses(columns, dimension, weight):
    """Return integer signed masses and total unsigned mass over full words."""
    target = 8
    labels = sorted(set(columns) - {0})
    masses = Counter()
    denominator = weight.denominator
    alphabet = range(1 << dimension)
    for images in product(alphabet, repeat=3):
        # H(8)=0. The first three basis labels have freely chosen images.
        hashes = {
            v: (
                (images[0] if v & 1 else 0)
                ^ (images[1] if v & 2 else 0)
                ^ (images[2] if v & 4 else 0)
            )
            for v in labels
        }
        flip_weights = [flip_outcomes(hashes[v], weight) for v in labels]
        for outcomes in product(*flip_weights):
            flips = dict(zip(labels, (flip for flip, _ in outcomes)))
            multiplicity = prod(count for _, count in outcomes)
            if not multiplicity:
                continue
            for message in range(16):
                received = sum(
                    (((v & message).bit_count() % 2) ^ flips.get(v, 0)) << i
                    for i, v in enumerate(columns)
                )
                sign = -1 if target & message else 1
                masses[received] += sign * multiplicity
    total = len(alphabet) ** 3 * denominator ** len(labels) * 16
    return masses, total


def best_tree_correlation(masses, n, depth):
    @cache
    def solve(mask, answers, queries_left):
        stop = abs(sum(mass for word, mass in masses.items() if (word & mask) == answers))
        if queries_left == 0:
            return stop
        options = [stop]
        for i in range(n):
            bit = 1 << i
            if not mask & bit:
                options.append(
                    solve(mask | bit, answers, queries_left - 1)
                    + solve(mask | bit, answers | bit, queries_left - 1)
                )
        return max(options)

    return solve(0, 0, depth)


def check_adaptive_decoders():
    cases = 0
    for columns in ((1, 2, 11), (1, 2, 11, 4, 13, 1, 0), (1, 2, 3, 4, 5, 0)):
        target = 8
        assert target not in columns
        assert all(a ^ b != target for a, b in combinations(columns, 2))
        has_triple = any(a ^ b ^ c == target for a, b, c in combinations(columns, 3))
        for dimension in (3, 4):
            core = Fraction(1, 1 << dimension)
            for weight in (Fraction(0), Fraction(1, 2), Fraction(2, 3)):
                masses, total = signed_word_masses(columns, dimension, weight)
                assert best_tree_correlation(masses, len(columns), 2) == 0
                actual = Fraction(best_tree_correlation(masses, len(columns), 3), total)
                triple_bias = abs(2 * success_curve(core * (1 + weight), core) - 1)
                assert actual == (triple_bias if has_triple else 0)
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"Exact short-recovery cover checks  {check_covers()}")
    print(f"Exact image pairs for noise-law checks  {check_moments()}")
    print(f"Exact subset counts for the additive extremum  {check_additive_extremum()}")
    print(f"Exact adaptive decoding optima  {check_adaptive_decoders()}")
