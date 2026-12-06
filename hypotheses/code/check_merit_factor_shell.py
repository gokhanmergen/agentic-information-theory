"""Check Hamming-shell demerit-factor means and finite counts with exact arithmetic."""

from fractions import Fraction
from math import comb, isqrt


def correlations(word, length):
    """The bits set in word represent minus signs."""
    return [
        length - lag
        - 2 * ((word ^ (word >> lag)) & ((1 << (length - lag)) - 1)).bit_count()
        for lag in range(1, length)
    ]


def twice_energy(corr):
    return 2 * sum(value * value for value in corr)


def shell_moment(length, radius, degree):
    if degree > length:
        return Fraction(0)
    return Fraction(
        sum(
            (-1) ** negative * comb(radius, negative) * comb(length - radius, degree - negative)
            for negative in range(degree + 1)
        ),
        comb(length, degree),
    )


def shell_mean_twice_energy(length, radius, corr):
    diagonal = length * (length - 1)
    overlap = 4 * sum(corr[1::2])
    q2 = shell_moment(length, radius, 2)
    q4 = shell_moment(length, radius, 4)
    return diagonal + q4 * (twice_energy(corr) - diagonal) + (q2 - q4) * overlap


def check_small_shells():
    checked = 0
    for length in range(2, 9):
        size = 1 << length
        corr = [correlations(word, length) for word in range(size)]
        energies = [twice_energy(values) for values in corr]
        shells = [[] for _ in range(length + 1)]
        for mask in range(size):
            shells[mask.bit_count()].append(mask)
        for center, values in enumerate(corr):
            for radius, masks in enumerate(shells):
                actual = Fraction(sum(energies[center ^ mask] for mask in masks), len(masks))
                predicted = shell_mean_twice_energy(length, radius, values)
                assert actual == predicted, (length, center, radius, actual, predicted)
                checked += 1
    print(f"Exact shell means verified for {checked} (length, center, radius) triples")


def check_legendre_shell():
    prime = 10007
    assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
    residues = {value * value % prime for value in range(prime)}
    length = 10578
    rotation = 2212
    center = sum(
        1 << index for index in range(length)
        if (index + rotation) % prime not in residues
    )
    radius = 550
    corr = correlations(center, length)
    mean = shell_mean_twice_energy(length, radius, corr) / length**2
    threshold = Fraction(1, 2)
    good_count = (1 - mean / threshold) * comb(length, radius)
    assert good_count > 2**3000
    print(
        f"Length {length}, radius {radius}: mean demerit {float(mean):.6f}, "
        "exact Markov bound gives more than 2^3000 words with merit factor >= 2"
    )


if __name__ == "__main__":
    check_small_shells()
    check_legendre_shell()
