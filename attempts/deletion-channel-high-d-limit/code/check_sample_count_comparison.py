"""Check finite identities used in the high-deletion sample comparison."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def check_continuous_spacing_moment():
    for m in range(1, 33):
        # Integrate g log(g) against m(1-g)^(m-1) by polynomial expansion.
        integral = sum(
            Fraction((-1) ** (j + 1) * m * comb(m - 1, j), (j + 2) ** 2)
            for j in range(m)
        )
        harmonic = sum(Fraction(1, i) for i in range(1, m + 2))
        assert integral == (1 - harmonic) / (m + 1)
    return 32


def check_discrete_spacings():
    checked = 0
    for n in range(1, 13):
        for m in range(n):
            remaining = n - m
            square_sum = 0
            rank_counts = Counter()
            for subset in combinations(range(n), m):
                endpoints = (-1, *subset, n)
                gaps = [b - a - 1 for a, b in zip(endpoints, endpoints[1:])]
                assert sum(gaps) == remaining
                rank_counts.update(dict(enumerate(gaps)))
                square_sum += sum(length**2 for length in gaps)
            assert len(set(rank_counts.values())) == 1
            moment = Fraction((m + 1) * square_sum, comb(n, m) * remaining**2)
            assert moment == Fraction(m + 1, remaining) + Fraction(
                2 * (m + 1) * (remaining - 1), remaining * (m + 2)
            )
            if n >= 2 * (m + 1):
                assert moment <= 3
            checked += 1
    return checked


def check_occupancy_and_extension():
    checked = 0
    for n in range(2, 8):
        for k in range(1, min(5, n) + 1):
            multiplicities = {}
            collisions = excess = 0
            for assignment in product(range(n), repeat=k):
                counts = Counter(assignment)
                occupied = tuple(sorted(counts))
                profile = tuple(counts[cell] for cell in occupied)
                multiplicities.setdefault(occupied, Counter())[profile] += 1
                collisions += sum(count for count in profile if count >= 2)
                excess += k - len(occupied)
            assert Fraction(collisions, n**k) == k * (1 - Fraction(n - 1, n) ** (k - 1))
            assert Fraction(excess, n**k) == k - n * (1 - Fraction(n - 1, n) ** k)
            assert Fraction(excess, n**k) <= Fraction(comb(k, 2), n)

            # Every occupied set has the same multiplicity law at fixed size.
            for m in range(1, k + 1):
                occupied_sets = list(combinations(range(n), m))
                reference = multiplicities[occupied_sets[0]]
                extensions = Counter()
                for occupied in occupied_sets:
                    assert multiplicities[occupied] == reference
                    available = sorted(set(range(n)) - set(occupied))
                    for fill in combinations(available, k - m):
                        full_set = tuple(sorted((*occupied, *fill)))
                        extensions[full_set] += 1
                assert len(extensions) == comb(n, k)
                assert set(extensions.values()) == {comb(k, m)}
            checked += 1
    return checked


def check_poisson_deficit():
    for k in range(1, 65):
        # Cancel the common e^(-k) from both sides of the identity.
        deficit = sum(Fraction((k - j) * k**j, factorial(j)) for j in range(k))
        assert deficit == Fraction(k ** (k + 1), factorial(k))
    return 64


if __name__ == "__main__":
    checked = (
        check_continuous_spacing_moment()
        + check_discrete_spacings()
        + check_occupancy_and_extension()
        + check_poisson_deficit()
    )
    lower = Fraction(125150570101, 10**12)
    upper = Fraction(166324057, 2500000000) / (1 - Fraction(7, 10))
    assert lower > Fraction(1221, 10**4)
    assert upper == Fraction(166324057, 750000000) < Fraction(221766, 10**6)
    print(f"Passed {checked} exact parameter checks and the literature-bound arithmetic.")
