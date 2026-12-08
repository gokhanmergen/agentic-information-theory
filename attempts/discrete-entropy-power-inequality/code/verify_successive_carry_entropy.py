#!/usr/bin/env python3
"""Exact finite-grid checks for successive uniform-jitter entropy gaps."""

from collections import Counter
from fractions import Fraction
from itertools import product

from verify_carry_entropy_bound import compositions, exponentiated_entropy


def carry_rows(grid, order):
    rows = [Counter() for _ in range(grid)]
    for sample in product(range(grid), repeat=order):
        carry, phase = divmod(sum(sample), grid)
        rows[phase][carry] += 1
    assert all(sum(row.values()) == grid ** (order - 1) for row in rows)
    return rows


def overhead_factor(weights, rows, order, step):
    """Exponentiate A_order at scale sum(weights) * grid ** order."""
    grid = len(rows)
    total = sum(weights.values())
    result = Fraction(1)
    for row in rows:
        output = Counter()
        for x, weight in weights.items():
            for carry, count in row.items():
                output[x + step * carry] += weight * count
        result *= exponentiated_entropy(output.values(), sum(output.values()))
    return result / exponentiated_entropy(weights.values(), total) ** (grid ** order)


def check_phase_identity():
    checks = 0
    for grid, order in product(range(2, 8), range(1, 6)):
        for prefix_total in range((order - 1) * (grid - 1) + 1):
            for last_two in product(range(grid), repeat=2):
                previous_phase = (prefix_total + last_two[0]) % grid
                carry, next_phase = divmod(prefix_total + sum(last_two), grid)
                relative_phase = (previous_phase - next_phase) % grid
                # The correction at relative_phase == 0 matters on the grid.
                via_phases = (
                    -((next_phase + relative_phase - prefix_total) // grid)
                    + (relative_phase > 0)
                )
                assert carry == via_phases
                checks += 1
    return checks


def binary_bound_factor(weights, grid, step, order):
    """Exponentiate TV times the mean binary entropy over grid phases."""
    keys = set(weights) | {x + step for x in weights}
    tv_numerator = sum(
        max(weights.get(x, 0) - weights.get(x - step, 0), 0) for x in keys
    )
    factor = Fraction(1)
    for numerator in range(grid):
        factor *= exponentiated_entropy((numerator, grid - numerator), grid)
    return factor ** (tv_numerator * grid ** (order - 1))


def check_overhead_concavity():
    checks = 0
    for grid in range(2, 5):
        rows = {order: carry_rows(grid, order) for order in range(1, 6)}
        for noise, step in product(compositions(4, 4), (1, 2, 3)):
            weights = dict(enumerate(noise))
            previous_factor = Fraction(1)
            previous_increment = None
            for order in range(2, 6):
                factor = overhead_factor(weights, rows[order], order, step)
                increment = factor / previous_factor ** grid
                assert 1 <= increment <= binary_bound_factor(weights, grid, step, order)
                if previous_increment is not None:
                    assert increment <= previous_increment ** grid
                assert increment ** (order - 1) <= factor
                previous_factor, previous_increment = factor, increment
                checks += 1
    return checks


if __name__ == "__main__":
    print(f"Successive phase identities: {check_phase_identity()}")
    print(f"Successive overhead comparisons: {check_overhead_concavity()}")
