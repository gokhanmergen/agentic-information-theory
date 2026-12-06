"""Exact finite checks of the stationary-scan Shearer decomposition."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random


def check_sweep(points, weights, order):
    """Check stationarity, reversal and the likelihood-ratio identities."""
    total = sum(weights)
    law = {
        tuple(point[i] for i in order): Fraction(weight, total)
        for point, weight in zip(points, weights)
        if weight
    }
    n = len(order)
    other_mass = [Counter() for _ in order]
    prefix_mass = [Counter() for _ in range(n + 1)]
    for x, mass in law.items():
        prefix_mass[n][x] = mass
        for i in range(n):
            other_mass[i][x[:i] + x[i + 1 :]] += mass
            prefix_mass[i][x[:i]] += mass

    def update(i, state):
        if state not in law:
            return 0
        return law[state] / other_mass[i][state[:i] + state[i + 1 :]]

    hybrid_laws = [Counter() for _ in range(n + 1)]
    forward_ratios = [Counter() for _ in order]
    reverse_ratios = [Counter() for _ in order]
    deficit_ratios = [Counter() for _ in order]
    for x, x_mass in law.items():
        for i in range(n):
            past = x[:i]
            prefix_kernel = prefix_mass[i + 1][x[: i + 1]] / prefix_mass[i][past]
            deficit_ratios[i][update(i, x) / prefix_kernel] += x_mass

        for u, u_mass in law.items():
            states = [u[:i] + x[i:] for i in range(n + 1)]
            forward_steps = [update(i, states[i + 1]) for i in range(n)]
            reverse_steps = [update(i, states[i]) for i in range(n)]
            joint = x_mass * prod(forward_steps)
            assert joint == u_mass * prod(reverse_steps)
            if not joint:
                continue
            for i, state in enumerate(states):
                hybrid_laws[i][state] += joint

            forward_factors = []
            reverse_factors = []
            reconstruction = []
            for i in range(n):
                past = u[:i]
                denom = prefix_mass[i][past]
                r_new = prefix_mass[i + 1][u[: i + 1]] / denom
                r_old = prefix_mass[i + 1][past + (x[i],)] / denom
                forward_factors.append(forward_steps[i] / r_new)
                reverse_factors.append(reverse_steps[i] / r_old)
                reconstruction.append(r_old)
                forward_ratios[i][forward_factors[-1]] += joint
                reverse_ratios[i][reverse_factors[-1]] += joint
            assert joint / (x_mass * u_mass) == prod(forward_factors)
            assert joint / (u_mass * prod(reconstruction)) == prod(reverse_factors)

    assert all(hybrid == law for hybrid in hybrid_laws)
    assert forward_ratios == deficit_ratios == reverse_ratios


def main():
    count = 0

    def run(alphabets, weight_vectors, orders):
        nonlocal count
        points = list(product(*(range(size) for size in alphabets)))
        for weights in weight_vectors:
            if any(weights):
                for order in orders:
                    check_sweep(points, weights, order)
                    count += 1

    run((2, 2), product(range(3), repeat=4), list(permutations(range(2))))
    run((2, 2, 2), product(range(2), repeat=8), list(permutations(range(3))))

    rng = Random(20261206)
    for alphabets in ((2, 3, 2), (3, 3, 2), (2, 2, 2, 2, 2)):
        n = len(alphabets)
        orders = [tuple(range(n)), tuple(reversed(range(n)))]
        weights = (
            [rng.randrange(5) for _ in range(prod(alphabets))] for _ in range(16)
        )
        run(alphabets, weights, orders)

    assert count == 1786
    print(f"Verified {count} exact law/order cases.")


if __name__ == "__main__":
    main()
