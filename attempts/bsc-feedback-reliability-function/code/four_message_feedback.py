"""Integer checks of the four-message feedback rule and its prefactor."""

from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement

# Reversing the output labels replaces a mask by its complement.
ACTIONS = tuple(range(1, 16, 2))
BALANCED = tuple(mask for mask in ACTIONS if mask.bit_count() == 2)
OUTER = 0b1001


def update(scores, mask):
    return tuple(sorted(score + ((mask >> index) & 1)
                        for index, score in enumerate(scores)))


def valid_outer(scores, mask):
    for side in (mask, mask ^ 15):
        first, last = sorted(scores[index] for index in range(4)
                             if (side >> index) & 1)
        if first == min(scores) and last == max(scores):
            return True
    return False


def check_exchange():
    checks = 0
    # Only equality and the sign of a gap after changing it by at most one matter.
    for offsets in combinations_with_replacement(range(7), 3):
        scores = (0,) + offsets
        for mask in BALANCED:
            if valid_outer(scores, mask):
                continue
            children = tuple(
                tuple(score + ((side >> index) & 1)
                      for index, score in enumerate(scores))
                for side in (mask, mask ^ 15)
            )
            assert all(valid_outer(child, OUTER) for child in children)
            checks += 1
    return checks


def check_cutoffs(maximum_horizon):
    @cache
    def value(scores, horizon, policy_only):
        if scores[0] + horizon <= 0:
            return 2 ** horizon
        if scores[0] > 0:
            return 0
        actions = (OUTER,) if policy_only else ACTIONS
        return max(sum(value(update(scores, side), horizon - 1, policy_only)
                       for side in (mask, mask ^ 15))
                   for mask in actions)

    checks = 0
    for horizon in range(1, maximum_horizon + 1):
        for scores in combinations_with_replacement(range(1 - horizon, 2), 4):
            assert value(scores, horizon, True) == value(scores, horizon, False)
            checks += 1
    return checks


def balanced_error(crossover_denominator, crossover_numerator, horizons):
    p = crossover_numerator
    q = crossover_denominator - p
    powers_p = [p ** exponent for exponent in range(max(horizons) + 1)]
    powers_q = [q ** exponent for exponent in range(max(horizons) + 1)]
    distribution = {(0, 0, 0, 0): 1}
    for length in range(max(horizons) + 1):
        if length in horizons:
            numerator = sum(count * sum(powers_p[score] * powers_q[length - score]
                                        for score in scores[1:])
                            for scores, count in distribution.items())
            yield length, Fraction(numerator, 4 * crossover_denominator ** length)

        next_distribution = {}
        for scores, count in distribution.items():
            assert scores[2] - scores[1] <= 1
            for mask in (OUTER, OUTER ^ 15):
                child = update(scores, mask)
                next_distribution[child] = next_distribution.get(child, 0) + count
        distribution = next_distribution


def check_tilts(a, maximum_horizon):
    # Check the child likelihood normalization for every labeled two-against-two split.
    p = a ** 3 / (1 + a ** 3)
    q = 1 - p
    decay = q * (a + a ** 2)
    checks = 0
    for outsider in range(4):
        for mask in BALANCED:
            factors = []
            for side in (mask, mask ^ 15):
                outside_increment = (side >> outsider) & 1
                inside_increments = side.bit_count() - outside_increment
                factors.append(q * a ** inside_increments / decay)
            assert sum(factors) == 1
            assert factors[0] == (1 if (mask >> outsider) & 1 else a) / (1 + a)
            checks += 1
    prefactor = (1 + a + 1 / a) / 3
    for length, error in balanced_error(p.denominator, p.numerator,
                                         (12, 36, maximum_horizon)):
        ratio = error / decay ** length
        assert 0 < ratio <= 3 / a
        print(f"  a={a}, n={length:3}: normalized error {float(ratio):.9f}")
    print(f"  a={a}: predicted limit {float(prefactor):.9f}")
    return checks


if __name__ == "__main__":
    print(f"Balanced exchanges checked: {check_exchange()}")
    print(f"Exact cutoff comparisons: {check_cutoffs(24)}")
    print(f"Exact tilt checks: {sum(check_tilts(a, 108) for a in (Fraction(1, 2), Fraction(2, 3)))}")
