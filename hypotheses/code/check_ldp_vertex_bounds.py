"""Exact arithmetic checks for the weak-privacy vertex reduction."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def layer_information(k, e, size):
    return (e - 1) ** 2 * (1 + 1 / e) * Fraction(
        size * (k - size), (k - 1) * (k + (e - 1) * size)
    )


def randomized_response(k, e):
    return {frozenset({i}): 1 / (e + k - 1) for i in range(k)}


def partition_channel(k, e, split):
    blocks = (frozenset(range(split)), frozenset(range(split, k)))
    return {block: 1 / (e + 1) for block in blocks}


def mix(left, right, weight):
    result = defaultdict(Fraction)
    for channel, scale in ((left, 1 - weight), (right, weight)):
        for subset, mass in channel.items():
            result[subset] += scale * mass
    return dict(result)


def check_channel(k, e, weights):
    delta = e - 1
    rows = [
        {subset: mass * (e if i in subset else 1) for subset, mass in weights.items()}
        for i in range(k)
    ]
    for row in rows:
        assert sum(row.values()) == 1

    information = []
    for i in range(k):
        for a in range(k):
            if a == i:
                continue
            # Compute directly from scores, then compare the balanced-set identity.
            entry = sum(
                (rows[a][subset] - prob) ** 2 / prob
                for subset, prob in rows[i].items()
                if prob
            )
            separated = sum(
                mass for subset, mass in weights.items() if a in subset and i not in subset
            )
            assert entry == delta**2 * (1 + 1 / e) * separated
            information.append(entry)

    layers = [Fraction(0)] * (k + 1)
    for subset, mass in weights.items():
        size = len(subset)
        layers[size] += mass * (k + delta * size) / k
    assert sum(layers) == 1
    mean = sum(information) / (k * (k - 1))
    assert mean == sum(weight * layer_information(k, e, s) for s, weight in enumerate(layers))

    t = 1 - layers[1]
    alpha = (e + k - 1) * min(weights.get(frozenset({i}), 0) for i in range(k))
    assert alpha >= 1 - (1 + (k - 1) * (e + k - 1) / delta) * t

    gamma = delta**2 / (e + k - 2)
    if e >= 2 * k * (k - 1) and mean >= gamma:
        assert t <= 3 * Fraction((k - 1) * (k - 2), e**2)
        assert alpha >= 1 - Fraction(1, k)
        assert Fraction((k - 2) ** 2) * layer_information(k, e, 1) < (k - 1) ** 2 * alpha * gamma
    return k * (k - 1) + 3


def main():
    pair_and_design_checks = 0
    for k in range(2, 10):
        threshold = 2 * k * (k - 1)
        for e in map(Fraction, (Fraction(11, 10), Fraction(41, 25), threshold, threshold + 7)):
            rr = randomized_response(k, e)
            for s in range(1, k):
                subsets = [frozenset(subset) for subset in combinations(range(k), s)]
                normalizer = len(subsets) * (k + (e - 1) * s) / k
                weights = {subset: 1 / normalizer for subset in subsets}
                pair_and_design_checks += check_channel(k, e, weights)
            for split in range(1, k):
                channel = partition_channel(k, e, split)
                for weight in (Fraction(1, 2), 1 / e**2, 1 / (10 * e**2)):
                    pair_and_design_checks += check_channel(k, e, mix(rr, channel, weight))

    bound_checks = 0
    for k in range(3, 129):
        threshold = 2 * k * (k - 1)
        for e in map(Fraction, (threshold, Fraction(threshold) + Fraction(1, 7), 3 * threshold)):
            a1 = layer_information(k, e, 1)
            a2 = layer_information(k, e, 2)
            assert a1 > a2 == max(layer_information(k, e, s) for s in range(2, k + 1))
            gap = 1 - a2 / a1
            assert gap >= Fraction(1, 3 * (k - 1))
            gamma = (e - 1) ** 2 / (e + k - 2)
            assert a1 / gamma == 1 + Fraction(k - 2, e * (e + k - 1))
            t_bound = (1 - gamma / a1) / gap
            assert t_bound <= 3 * Fraction((k - 1) * (k - 2), e**2)
            alpha_bound = 1 - (1 + (k - 1) * (e + k - 1) / (e - 1)) * t_bound
            assert alpha_bound >= 1 - Fraction(1, k)
            assert Fraction((k - 2) ** 2, (k - 1) ** 2) < alpha_bound * gamma / a1
            bound_checks += 6
    print(f"{pair_and_design_checks:,} exact design and pair checks, {bound_checks:,} exact bound checks")


if __name__ == "__main__":
    main()
