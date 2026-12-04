#!/usr/bin/env python3
"""Exact-rational certificates for the printed majority-witness gaps and pipe budget.

Each natural log on [1, 2] is enclosed by the atanh series and its explicit
geometric tail. Range reduction uses powers of two. The only comparisons are
between exact rational endpoints. The endpoints certify the finite entropy
expressions in the proof of Theorem 4 and use its analytic rate bounds.
"""

from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Interval:
    lower: Q
    upper: Q

    def __add__(self, other):
        return Interval(self.lower + other.lower, self.upper + other.upper)

    def scale(self, value):
        a, b = value * self.lower, value * self.upper
        return Interval(min(a, b), max(a, b))

    def divide_positive(self, denominator):
        if denominator.lower <= 0:
            raise ValueError("The denominator interval must be positive.")
        endpoints = (
            self.lower / denominator.lower,
            self.lower / denominator.upper,
            self.upper / denominator.lower,
            self.upper / denominator.upper,
        )
        return Interval(min(endpoints), max(endpoints))


def log_unit_interval(x, terms=32):
    if not 1 <= x <= 2:
        raise ValueError("Log-series argument must lie in [1, 2].")
    z = (x - 1) / (x + 1)
    partial = 2 * sum((z ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), Q(0))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return Interval(partial, partial + tail)


LOG_TWO = log_unit_interval(Q(2))


def log_rational(x):
    if x <= 0:
        raise ValueError("Log argument must be positive.")
    exponent = 0
    while x < 1:
        x *= 2
        exponent -= 1
    while x > 2:
        x /= 2
        exponent += 1
    return log_unit_interval(x) + LOG_TWO.scale(exponent)


def binary_entropy(p):
    nats = log_rational(p).scale(-p) + log_rational(1 - p).scale(p - 1)
    return nats.divide_positive(LOG_TWO)


def verify(label, enclosure, target):
    if enclosure.lower <= target:
        raise RuntimeError(f"{label} did not certify the printed lower bound {target}.")
    print(f"{label} > {target} (exact rational endpoint comparison)")


def main():
    p = Q(19, 40)
    q = 3 * p**2 * (1 - p) + p**3
    weight = q**2 + (1 - q)**2
    relay_lower = Interval(Q(1), Q(1)) + binary_entropy(q**2 / weight).scale(-1)
    gap = relay_lower.scale(weight / 3) + binary_entropy(p) + Interval(-1 - Q(1, 1203), -1 - Q(1, 1203))
    verify("Three-letter gap at p=19/40", gap, Q("0.00006012"))

    gap = (
        binary_entropy(Q(2, 5)).scale(Q(16, 25))
        + binary_entropy(Q(8, 35)).scale(Q(-7, 50))
        + binary_entropy(Q(6, 13)).scale(Q(-1, 100))
        + Interval(Q(-1, 2), Q(-1, 2))
    )
    verify("Two-letter entropy-expression gap at p=2/5", gap, Q("0.002879333"))

    budget = binary_entropy(Q(6, 13)).scale(Q(13, 50))
    lower, upper = Q("0.258889"), Q("0.258890")
    if not lower < budget.lower <= budget.upper < upper:
        raise RuntimeError("The two-letter pipe budget lies outside the printed decimal enclosure.")
    print("Two-letter pipe budget is in (0.258889, 0.258890) (exact rational endpoint comparison)")


if __name__ == "__main__":
    main()
