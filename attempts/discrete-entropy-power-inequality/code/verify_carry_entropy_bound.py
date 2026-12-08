#!/usr/bin/env python3
"""Exact finite checks for the ordered-channel and uniform-jitter estimates."""

from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
from math import comb, factorial


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, size - 1):
            yield (first, *rest)


def exponentiated_entropy(weights, total):
    """Exponentiate the sum of weight * log(total / weight) exactly."""
    result = Fraction(1)
    for weight in weights:
        if weight:
            result *= Fraction(total, weight) ** weight
    return result


def binary_exponentiated_entropy(left, total):
    return exponentiated_entropy((left, total - left), total)


def check_tree_channels():
    # A star with center 0. For edge (0, leaf), one cut side is {leaf}.
    rows = tuple(compositions(3, 3))
    row_entropy = {row: exponentiated_entropy(row, 3) for row in rows}
    checks = 0
    for all_rows in product(rows, repeat=4):
        distances = [
            sum(abs(x - y) for x, y in zip(all_rows[0], row)) // 2
            for row in all_rows[1:]
        ]
        for prior in ((1, 1, 1, 1), (0, 2, 1, 1), (1, 0, 0, 3)):
            output = [
                sum(weight * p for weight, p in zip(prior, column))
                for column in zip(*all_rows)
            ]
            information = exponentiated_entropy(output, 12)
            for weight, row in zip(prior, all_rows):
                information /= row_entropy[row] ** weight
            bound = Fraction(1)
            for weight, distance in zip(prior[1:], distances):
                bound *= binary_exponentiated_entropy(weight, 4) ** distance
            assert 1 <= information <= bound
            checks += 1
    return checks


def uniform_interval_factor(carry, length):
    # The corresponding log is q_total * g_length for this carry law.
    if length == 0:
        return Fraction(1)
    windows = (sum(carry[max(0, end - length + 1):end + 1])
               for end in range(length + len(carry) - 1))
    return exponentiated_entropy(windows, sum(carry))


def compare_additive(weights, carry, step):
    """Compare the entropy increase to the CDF bound after exponentiation."""
    p_total, q_total = sum(weights.values()), sum(carry)
    output = Counter()
    for x, x_weight in weights.items():
        for j, j_weight in enumerate(carry):
            output[x + step * j] += x_weight * j_weight
    shift_keys = set(weights) | {x + step for x in weights}
    tv_numerator = sum(abs(weights.get(x, 0) - weights.get(x - step, 0))
                       for x in shift_keys) // 2
    information = (exponentiated_entropy(output.values(), p_total * q_total)
                   / exponentiated_entropy(weights.values(), p_total) ** q_total)
    bound = Fraction(1)
    for cumulative in accumulate(carry):
        bound *= binary_exponentiated_entropy(cumulative, q_total) ** tv_numerator
    assert 1 <= information <= bound
    length = p_total // tv_numerator
    upper_weight = p_total - length * tv_numerator
    lower_weight = tv_numerator - upper_weight
    sharp_bound = (uniform_interval_factor(carry, length) ** lower_weight
                   * uniform_interval_factor(carry, length + 1) ** upper_weight)
    assert information <= sharp_bound <= bound
    return information == sharp_bound


def check_additive_channels():
    checks = 0
    for noise, carry, step in product(compositions(5, 4), compositions(4, 4), (1, 2, 3)):
        compare_additive(dict(enumerate(noise)), carry, step)
        checks += 1
    return checks


def check_equality():
    checks = 0
    for length, step, first_weight in product(range(1, 8), (1, 2, 3), (1, 2)):
        # Lengths L and L+1 with mixture weights first_weight/3 and its complement.
        weights = {step * j: first_weight * (length + 1) for j in range(length)}
        weights.update({step * (length + 5 + j): (3 - first_weight) * length
                        for j in range(length + 1)})
        for carry in ((1, 1, 1, 1), (0, 1, 1, 1), (2, 0, 0, 1)):
            assert compare_additive(weights, carry, step)
            checks += 1
    return checks


def irwin_hall(x, count, power):
    # CDF for power=count, density for power=count-1. The checked x avoid knots.
    return sum((-1) ** i * comb(count, i) * (x - i) ** power
               for i in range(count + 1) if x > i) / factorial(power)


def check_carry_cdfs():
    checks = 0
    for count, denominator in product(range(2, 13), range(2, 13)):
        for numerator in range(1, denominator):
            fraction = Fraction(numerator, denominator)
            cdf = Fraction(0)
            for j in range(count):
                density = irwin_hall(j + fraction, count, count - 1)
                assert density >= 0
                cdf += density
                assert cdf == irwin_hall(j + fraction, count - 1, count - 1)
                checks += 1
            assert cdf == 1
    return checks


if __name__ == "__main__":
    print(f"Tree channel comparisons: {check_tree_channels()}")
    print(f"Additive channel comparisons: {check_additive_channels()}")
    print(f"Equality cases: {check_equality()}")
    print(f"Conditional carry CDF identities: {check_carry_cdfs()}")
