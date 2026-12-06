"""Replay the mixture and disjoint-support Bayes identities in exact arithmetic."""

from fractions import Fraction
from itertools import product
from math import prod


def likelihood(law, word):
    return prod((law[symbol] for symbol in word), start=Fraction(1))


def check_positive_mixture():
    coarse_scale = Fraction(1, 2)
    fine_scale = Fraction(1, 8)
    targets = [
        tuple(Fraction(count, 12) for count in counts)
        for counts in [(6, 6, 0), (6, 4, 2), (2, 4, 6), (0, 6, 6)]
    ]
    alphabet = range(3)
    center_sets = [(coarse_scale, targets[::3]), (fine_scale, targets)]
    experts = []
    for scale, centers in center_sets:
        for center in centers:
            law = tuple((mass + scale / 3) / (1 + scale) for mass in center)
            assert sum(law) == 1 and all(mass > 0 for mass in law)
            experts.append((scale, center, law, Fraction(1, 2 * len(centers))))

    def mixture(word):
        return sum(weight * likelihood(law, word) for _, _, law, weight in experts)

    checks = 0
    for size in range(7):
        words = list(product(alphabet, repeat=size))
        assert sum(map(mixture, words)) == 1
        for word in words:
            prefix_mass = mixture(word)
            assert sum(mixture(word + (y,)) / prefix_mass for y in alphabet) == 1
            assert prod(
                mixture(word[:t + 1]) / mixture(word[:t]) for t in range(size)
            ) == prefix_mass
            for target in targets:
                for scale, _ in center_sets:
                    _, center, _, weight = next(
                        expert for expert in experts
                        if expert[0] == scale
                        and max(3 * abs(p - q) for p, q in zip(target, expert[1])) <= scale
                    )
                    assert weight * likelihood(target, word) <= (1 + scale)**size * prefix_mass
                    for true_mass, center_mass in zip(target, center):
                        f, r = 3 * true_mass, 3 * center_mass + scale
                        assert f <= r <= f + 2 * scale
                        assert (r - f)**2 / r <= 8 * scale**2 / (f + scale)
                    checks += 1
    return checks


def log2_power(ratio):
    """Evaluate log2 exactly on the powers of two used by the bump prior."""
    for value in (ratio.numerator, ratio.denominator):
        assert value & (value - 1) == 0
    return ratio.numerator.bit_length() - ratio.denominator.bit_length()


def check_bump_prior():
    checks = 0
    for cells in range(1, 4):
        for mass in (Fraction(1, 8), Fraction(1, 2 * cells), Fraction(1, 3 * cells)):
            laws = [
                (1 - cells * mass,) + tuple(
                    mass if bit == choice else Fraction(0)
                    for choice in bits for bit in range(2)
                )
                for bits in product(range(2), repeat=cells)
            ]
            for size in range(6):
                bayes_bits = Fraction(0)
                information_bits = Fraction(0)
                total = Fraction(0)
                for word in product(range(2 * cells + 1), repeat=size):
                    likelihoods = [likelihood(law, word) for law in laws]
                    evidence = sum(likelihoods)
                    if evidence == 0:
                        continue
                    mixture_mass = evidence / len(laws)
                    total += mixture_mass
                    predictive = [
                        sum(p * law[y] for p, law in zip(likelihoods, laws)) / evidence
                        for y in range(2 * cells + 1)
                    ]
                    assert sum(predictive) == 1
                    for p, law in zip(likelihoods, laws):
                        if p > 0:
                            information_bits += p / len(laws) * log2_power(p / mixture_mass)
                            bayes_bits += p / len(laws) * sum(
                                mass_y * log2_power(mass_y / predicted)
                                for mass_y, predicted in zip(law, predictive)
                                if mass_y > 0
                            )
                    checks += 1
                assert total == 1
                assert bayes_bits == cells * mass * (1 - mass)**size
                assert information_bits == cells * (1 - (1 - mass)**size)
    return checks


if __name__ == "__main__":
    print(f"{check_positive_mixture():,} exact mixture comparisons")
    print(f"{check_bump_prior():,} exact supported sample cases")
