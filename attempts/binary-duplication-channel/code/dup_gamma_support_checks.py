"""Exact finite checks for the Gamma interpolation in the 2026-12-05 attempt."""

from fractions import Fraction
from math import comb, factorial, prod


def check_histograms():
    checks = 0
    for q in (Fraction(1, 31), Fraction(1, 8), Fraction(1, 2)):
        # Convolve with a geometric holding time, using its one-step recurrence.
        previous = [Fraction(1)] + [Fraction(0)] * 80
        for r in range(1, 25):
            row = [Fraction(0)]
            for s in range(1, len(previous)):
                row.append(q * previous[s - 1] + (1 - q) * row[s - 1])
                histogram = (comb(s - 1, r - 1) * q ** (r - 1)
                             * (1 - q) ** (s - r)) if s >= r else 0
                assert row[s] / q == histogram
                checks += 1
            previous = row
    return checks


def check_interpolation():
    checks = 0
    for n in range(2, 33):
        nodes = range(1, n + 1)
        # Distinct signed data, to check both signs of the correction.
        values = [Fraction((-1) ** j, 2 * j + 1) for j in nodes]
        denominators = [prod(j - k for k in nodes if k != j) for j in nodes]
        for z, value in zip(nodes, values):
            interpolated = sum(
                v * prod(z - k for k in nodes if k != j) / denominator
                for j, v, denominator in zip(nodes, values, denominators)
            )
            assert interpolated == value
            checks += 1
        coefficient_sum = sum(Fraction(1, abs(d)) for d in denominators)
        assert coefficient_sum == Fraction(2 ** (n - 1), factorial(n - 1))
        assert coefficient_sum * (4 * n) ** (n - 1) <= 50 ** n
        checks += 2
    return checks


if __name__ == "__main__":
    print(f"{check_histograms()} exact run-row histogram comparisons")
    print(f"{check_interpolation()} exact interpolation and growth comparisons")
