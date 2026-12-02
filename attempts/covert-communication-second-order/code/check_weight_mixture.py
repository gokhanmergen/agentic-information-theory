"""Compare two evaluations of the squared likelihood-ratio distance exactly."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def main():
    r0 = (Fraction(2, 5), Fraction(3, 5))
    r1 = (Fraction(4, 5), Fraction(1, 5))
    scores = tuple(alternative / null - 1 for null, alternative in zip(r0, r1))
    chi_squared = sum(null * score**2 for null, score in zip(r0, scores))
    cases = 0
    for length in range(1, 9):
        words = tuple(product(range(2), repeat=length))
        for weight in range(length + 1):
            activity = Fraction(weight, length)
            supports = tuple(combinations(range(length), weight))
            direct = Fraction(0)
            for word in words:
                fixed_likelihood = sum(
                    prod(1 + scores[word[i]] for i in support)
                    for support in supports
                ) / Fraction(len(supports))
                iid_likelihood = prod(1 + activity * scores[symbol] for symbol in word)
                null_mass = prod(r0[symbol] for symbol in word)
                direct += null_mass * (fixed_likelihood - iid_likelihood) ** 2
            orthogonal = Fraction(0)
            for size in range(2, length + 1):
                incidence = Fraction(comb(weight, size), comb(length, size))
                orthogonal += (
                    comb(length, size)
                    * chi_squared**size
                    * (incidence - activity**size) ** 2
                )
            assert direct == orthogonal, (length, weight, direct, orthogonal)
            cases += 1
    print(f"Exact squared likelihood-ratio identity: {cases} rational instances")


if __name__ == "__main__":
    main()
