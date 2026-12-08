#!/usr/bin/env python3
"""Exact finite checks for the Bernoulli interval-discrepancy proof."""

from fractions import Fraction
from math import comb, prod


def binomial(trials, successes, parameter):
    return comb(trials, successes) * parameter**successes * (
        1 - parameter
    )**(trials - successes)


def chebyshev_polynomials(degree):
    """Coefficients in p of cos(j arccos(1-2p)), starting at j=0."""
    values = [[1], [1, -2]]
    for j in range(2, degree + 1):
        previous = values[-1]
        polynomial = [0] * (j + 1)
        for i, coefficient in enumerate(previous):
            polynomial[i] += 2 * coefficient
            polynomial[i + 1] -= 4 * coefficient
        for i, coefficient in enumerate(values[-2]):
            polynomial[i] -= coefficient
        values.append(polynomial)
    return values[:degree + 1]


def check_kernel():
    for m in range(2, 129):
        coefficients = [Fraction(m - abs(j), m**2) for j in range(1 - m, m)]
        assert sum(coefficients) == 1
        assert sum(coefficient**2 for coefficient in coefficients) == Fraction(
            2 * m**2 + 1, 3 * m**3
        )
    return 127


def check_gated_inversion():
    split_checks = 0
    inversion_checks = 0
    for n in range(2, 25):
        first = n // 2
        second = n - first
        parameters = {Fraction(0), Fraction(1), Fraction(1, 5), Fraction(5, 8)}
        split = [
            [
                Fraction(comb(first, a) * comb(second, b), comb(n, a + b))
                for b in range(second + 1)
            ]
            for a in range(first + 1)
        ]
        gate = [
            a for a in range(first + 1)
            if Fraction(1, 4) <= Fraction(a, first) <= Fraction(3, 4)
        ]
        polynomials = chebyshev_polynomials(second)
        for p in sorted(parameters):
            totals = [binomial(n, s, p) for s in range(n + 1)]
            first_law = [binomial(first, a, p) for a in range(first + 1)]
            second_law = [binomial(second, b, p) for b in range(second + 1)]
            for a in range(first + 1):
                for b in range(second + 1):
                    assert totals[a + b] * split[a][b] == first_law[a] * second_law[b]
                    split_checks += 1
            for j, coefficients in enumerate(polynomials):
                eigenvalue = Fraction(
                    comb(2 * second, second + j), comb(2 * second, second)
                )
                estimator = [
                    sum(
                        coefficient * prod(
                            Fraction(2 * b + 1 + 2 * i, 2 * (second + 1 + i))
                            for i in range(k)
                        )
                        for k, coefficient in enumerate(coefficients)
                    ) / eigenvalue
                    for b in range(second + 1)
                ]
                expected = sum(
                    coefficient * p**k for k, coefficient in enumerate(coefficients)
                )
                assert sum(q * a for q, a in zip(second_law, estimator)) == expected
                gated = sum(
                    totals[a + b] * split[a][b] * estimator[b]
                    for a in gate for b in range(second + 1)
                )
                assert gated == sum(first_law[a] for a in gate) * expected
                inversion_checks += 1
    return split_checks, inversion_checks


def curvature(n, s, log_moments):
    difference = log_moments[s + 1] - 2 * log_moments[s] + log_moments[s - 1]
    return n - s * (n - s) * difference


def check_curvature():
    epsilon = Fraction(1, 10**12)
    checks = 0
    harmonic = [Fraction(0)]
    for step in range(1, 129):
        harmonic.append(harmonic[-1] + Fraction(1, step))
    h = [Fraction(0)] + [s * harmonic[s - 1] for s in range(1, 129)]
    for n in range(4, 129, 2):
        log_reference = [h[s] + h[n - s] - h[n] for s in range(n + 1)]
        log_perturbed = [
            value + epsilon * (-1)**s for s, value in enumerate(log_reference)
        ]
        for s in range(2, n - 1):
            assert curvature(n, s, log_reference) == 0
            assert curvature(n, s, log_perturbed) == 4 * epsilon * s * (n - s) * (-1)**s
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"{check_kernel()} exact circle-kernel normalization checks")
    split_checks, inversion_checks = check_gated_inversion()
    print(f"{split_checks} exact hypergeometric split checks")
    print(f"{inversion_checks} exact gated polynomial inversion checks")
    print(f"{check_curvature()} exact curvature coefficient checks")
