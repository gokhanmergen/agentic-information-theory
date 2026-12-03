"""Check exact one-cell moment splits and Poisson kernel coefficients."""

from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def check_cell(left_root, root_width, order, seed):
    left = left_root**2
    right = (left_root + root_width)**2
    rates = [
        left + (right - left) * F(index**2, order**2)
        for index in range(order + 1)
    ]
    centered = [rate - right for rate in rates]
    initial = [(index + 1) ** seed for index in range(order + 1)]
    weights = [F(weight, sum(initial)) for weight in initial]

    # Barycentric interpolation weights at order+1 distinct nodes
    # annihilate every polynomial of degree less than order.
    direction = [
        1 / prod(rate - other for other in rates if other != rate)
        for rate in rates
    ]
    positive_step = min(
        weight / -delta
        for weight, delta in zip(weights, direction)
        if delta < 0
    )
    negative_step = min(
        weight / delta
        for weight, delta in zip(weights, direction)
        if delta > 0
    )
    plus = [
        weight + positive_step * delta
        for weight, delta in zip(weights, direction)
    ]
    minus = [
        weight - negative_step * delta
        for weight, delta in zip(weights, direction)
    ]
    plus_probability = negative_step / (positive_step + negative_step)
    assert all(
        weight == plus_probability * upper + (1 - plus_probability) * lower
        for weight, upper, lower in zip(weights, plus, minus)
    )
    squared_radius = (right - left)**2 / right
    assert squared_radius <= (2 * root_width)**2
    assert 3 * (2 * root_width)**2 <= F(order, 4)  # e < 3

    checked = 0
    for sparse in (plus, minus):
        assert min(sparse) == 0
        assert sum(sparse) == 1
        differences = [after - before for after, before in zip(sparse, weights)]
        for degree in range(order + 6):
            moment = sum(
                delta * node**degree for delta, node in zip(differences, centered)
            )
            if degree < order:
                assert moment == 0
            pair_coefficient = sum(
                first_weight * second_weight * (first * second / right)**degree
                for first, first_weight in zip(centered, differences)
                for second, second_weight in zip(centered, differences)
            )
            assert pair_coefficient == moment**2 / right**degree
            assert 0 <= pair_coefficient <= 4 * squared_radius**degree
            if degree >= order:
                assert pair_coefficient / factorial(degree) <= (
                    4 * (3 * squared_radius / order)**degree
                )
            checked += 1
    return checked


def main():
    cases = list(product(
        (F(0), F(1, 32), F(1), F(11), F(100_000)),
        (F(1, 16), F(1, 8), F(1, 6), F(1, 5)),
        range(2, 9),
        range(1, 4),
    ))
    checked = sum(check_cell(*case) for case in cases)
    print(f"{len(cases)} exact cell splits and {checked} exact coefficient checks passed")


if __name__ == "__main__":
    main()
