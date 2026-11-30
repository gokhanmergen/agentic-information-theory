"""Recompute the size and rate of Yu's length-672 code (arXiv:2609.33625, §8.2)."""

from collections import Counter
from fractions import Fraction
import json

FIRST = (3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60)
SECOND = (8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55)
WEIGHTS = (2, 2, 9, 3, 3, 4)
BLOCKS = 112
CUT = 1188
RATE_LOWER = "1.31863902920327531492028443956481"
RATE_UPPER = "1.31863902920327531492028443956483"


def digits(value):
    return tuple((value >> coordinate) & 1 for coordinate in range(len(WEIGHTS)))


def scores(words):
    return Counter(
        sum(bit * weight for bit, weight in zip(digits(word), WEIGHTS))
        for word in words
    )


def powers(seed):
    """Count sequences of exactly BLOCKS independent seed words."""
    counts = [1]
    for _ in range(BLOCKS):
        updated = [0] * (len(counts) + max(seed))
        for total, ways in enumerate(counts):
            for increment, multiplicity in seed.items():
                updated[total + increment] += ways * multiplicity
        counts = updated
    return counts


def log_interval(x, terms=36):
    """Rational enclosure of ln(x) for 1 <= x <= 2."""
    z = (x - 1) / (x + 1)
    zz = z * z
    power = z
    partial = Fraction(0)
    for j in range(terms):
        partial += 2 * power / (2 * j + 1)
        power *= zz
    return partial, partial + 2 * power / ((2 * terms + 1) * (1 - zz))


def main():
    outputs = {
        tuple(a + b for a, b in zip(digits(x), digits(y)))
        for x in FIRST
        for y in SECOND
    }
    if len(outputs) != len(FIRST) * len(SECOND):
        raise AssertionError("Seed outputs collide")

    score_a, score_b = scores(FIRST), scores(SECOND)
    a, b = powers(score_a), powers(score_b)
    if sum(a) != len(FIRST) ** BLOCKS or sum(b) != len(SECOND) ** BLOCKS:
        raise AssertionError("The convolution lost seed sequences")
    max_score = BLOCKS * sum(WEIGHTS)
    if not 0 < 2 * CUT <= max_score:
        raise AssertionError("The two gluing branches are not separated")
    count_a = 2 * sum(a[:CUT]) + a[CUT]
    count_b = sum(b[CUT : max_score - CUT + 1])

    product = count_a * count_b
    length = BLOCKS * len(WEIGHTS)
    exponent = product.bit_length() - 1
    x_low, x_high = log_interval(Fraction(product, 1 << exponent))
    two_low, two_high = log_interval(Fraction(2))
    lower = (exponent + x_low / two_high) / length
    upper = (exponent + x_high / two_low) / length
    if not Fraction(RATE_LOWER) < lower <= upper < Fraction(RATE_UPPER):
        raise AssertionError("Could not verify the published rate enclosure")

    print(json.dumps({
        "length": length,
        "seed_outputs": len(outputs),
        "seed_score_counts": [dict(sorted(score_a.items())), dict(sorted(score_b.items()))],
        "first_messages": count_a,
        "second_messages": count_b,
        "rate_interval": [RATE_LOWER, RATE_UPPER],
    }))


if __name__ == "__main__":
    main()
