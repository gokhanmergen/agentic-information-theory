#!/usr/bin/env python3
"""Verify the finite certificates for the product-state entropy expansion."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import prod

PARTIES = frozenset("ABCDE")
FOUR_PARTY_ORDER = (
    "A", "B", "C", "D", "AB", "AC", "AD", "BC", "BD", "CD",
    "ABC", "ABD", "ACD", "BCD", "ABCD",
)
RAYS = (
    (3, 3, 2, 2, 4, 3, 3, 3, 3, 4, 4, 4, 3, 3, 2),
    (3, 3, 3, 3, 4, 4, 4, 4, 4, 6, 5, 5, 5, 5, 2),
)
COMMON_ROWS = ("ABC", "ACB", "ADB", "BCA", "BDA", "CD", "CE", "DE")
EXTRA_ROWS = (("AEB", "BEA"), ("AE", "BE"))


def small_side(parties):
    side = frozenset(parties)
    return side if len(side) <= 2 else PARTIES - side


def entropy_form(terms):
    coefficients = Counter()
    for coefficient, parties in terms:
        side = small_side(parties)
        if side:
            coefficients[side] += coefficient
    return coefficients


def information_form(rows):
    terms = []
    for first, second, *condition in rows:
        terms.extend(((1, [first, *condition]), (1, [second, *condition]),
                      (-1, condition), (-1, [first, second, *condition])))
    return entropy_form(terms)


def evaluate(coefficients, entropies):
    return sum(coefficient * entropies[side] for side, coefficient in coefficients.items())


def check_exact_certificates():
    cuts = [frozenset(side) for size in (1, 2) for side in combinations("ABCDE", size)]
    excitations = [frozenset(side) for size in range(2, 6)
                   for side in combinations("ABCDE", size)]
    generators = [{side: int(bool(side & excited) and bool(excited - side)) for side in cuts}
                  for excited in excitations]

    for index, (ray, extra) in enumerate(zip(RAYS, EXTRA_ROWS), start=1):
        entropy = {small_side(side): value for side, value in zip(FOUR_PARTY_ORDER, ray)}
        rows = COMMON_ROWS + extra
        assert all(evaluate(information_form([row]), entropy) == 0 for row in rows)
        coefficient = information_form(rows)
        histogram = Counter(evaluate(coefficient, generator) for generator in generators)
        expected = ({1: 2, 2: 11, 3: 11, 6: 2}, {1: 1, 2: 10, 3: 11, 4: 1, 5: 1, 6: 2})
        assert histogram == expected[index - 1]
        coefficient_norm = sum(map(abs, coefficient.values()))
        assert coefficient_norm == (35, 29)[index - 1]
        print(f"Ray {index}: ten tight rows, 26 cut evaluations, coefficient norm {coefficient_norm}")

    ingleton_rows = ("ABC", "ABD", "CD")
    ingleton = information_form(ingleton_rows)
    ingleton.subtract(information_form(["AB"]))
    assert all(evaluate(ingleton, generator) >= 0 for generator in generators)
    assert evaluate(ingleton, generators[-1]) == 0

    zy_rows = ("CDA", "CDA", "CDB", "ACD", "ADC", "AB")
    for order in permutations("ABCDE"):
        relabel = str.maketrans("ABCDE", "".join(order))
        zy = information_form([row.translate(relabel) for row in zy_rows])
        zy.subtract(information_form(["CD".translate(relabel)]))
        assert all(evaluate(zy, generator) >= 0 for generator in generators)

    # The distance-three support makes every one- and two-party marginal diagonal.
    support = (("10010", 2), ("01100", 2), ("00001", 1), ("00112", 1))
    assert min(sum(x != y for x, y in zip(a, b))
               for (a, _), (b, _) in combinations(support, 2)) == 3
    assert sum(ingleton.values()) == 0  # cancels log2(6)
    product = Fraction(1)
    for side, coefficient in ingleton.items():
        if not coefficient:
            continue
        counts = Counter()
        for word, count in support:
            counts[tuple(word[ord(party) - ord("A")] for party in sorted(side))] += count
        product *= Fraction(prod(count ** count for count in counts.values())) ** (-coefficient)
    assert product == Fraction(8, 9) ** 6
    print("Exact Ingleton and relabelled Zhang–Yeung cut checks, and 2^(6 Ingleton) = (8/9)^6")


def check_spectra():
    import numpy as np

    def entropy(weights):
        positive = weights[weights > 0]
        return -sum(positive * np.log2(positive))

    rng = np.random.default_rng(56184)
    count = 0
    max_error = 0.0
    for shape in ((2, 2), (2, 13), (4, 4), (7, 23), (23, 7), (41, 41)):
        for trial in range(30):
            phi = rng.normal(size=shape) + 1j * rng.normal(size=shape)
            phi[0, 0] = 0
            phi[1:, 1:] *= 10 ** -(trial % 5)
            phi /= np.linalg.norm(phi)
            crossing_weight = np.linalg.norm(phi[1:, 1:]) ** 2
            entropy_phi = entropy(np.linalg.svd(phi, compute_uv=False) ** 2)
            for epsilon in (0.25, 0.1, 0.01, 0.0001, 0.000001, 0.00000001):
                psi = np.sqrt(epsilon) * phi
                psi[0, 0] = np.sqrt(1 - epsilon)
                spectrum = np.linalg.svd(psi, compute_uv=False) ** 2
                tail = sum(spectrum[1:])
                assert abs(tail - epsilon * crossing_weight) <= 6 * epsilon ** 1.5
                # Use the tail weight to avoid cancellation in the dominant eigenvalue.
                entropy_psi = entropy(spectrum[1:]) - (1 - tail) * np.log1p(-tail) / np.log(2)
                expected = entropy_phi + crossing_weight * np.log2(1 / epsilon)
                error = abs(entropy_psi / epsilon - expected)
                assert error <= 11
                max_error = max(max_error, error)
                count += 1
    print(f"{count} numerical spectral comparisons, maximum error/epsilon {max_error:.6f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spectral", action="store_true", help="also run numerical NumPy checks")
    args = parser.parse_args()
    check_exact_certificates()
    if args.spectral:
        check_spectra()
