"""Exact interval replay of finite checks in the ribbon approximation attempt."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product

ONE = F(1)


def floor_log2(value):
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    return exponent - (value < F(2) ** exponent)


def ceil_log2(value):
    exponent = floor_log2(value)
    return exponent + (value != F(2) ** exponent)


def binary_log_series(value, terms):
    ratio = (value - 1) / (value + 1)
    ratio_squared = ratio * ratio
    power = ratio
    total = F(0)
    for index in range(terms):
        total += 2 * power / (2 * index + 1)
        power *= ratio_squared
    tail = 2 * power / ((2 * terms + 1) * (1 - ratio_squared))
    return total, total + tail


@lru_cache(maxsize=2048)
def log_bounds(value, terms):
    if value < 1:
        lower, upper = log_bounds(1 / value, terms)
        return -upper, -lower
    exponent = floor_log2(value)
    lower, upper = binary_log_series(value / (F(2) ** exponent), terms)
    log_two = binary_log_series(F(2), terms)
    extras = [exponent * end for end in log_two]
    return lower + min(extras), upper + max(extras)


def kl_bounds(law, reference, terms):
    lower = upper = F(0)
    for mass, base in zip(law, reference):
        if mass:
            low, high = log_bounds(mass / base, terms)
            lower += mass * low
            upper += mass * high
    return max(F(0), lower), upper


def coefficients(law, reference, projections, accuracy):
    terms = 8
    while True:
        denominator_low, denominator_high = kl_bounds(law, reference, terms)
        if denominator_low > 0:
            brackets = []
            for groups in projections:
                low, high = kl_bounds(
                    marginal(law, groups), marginal(reference, groups), terms
                )
                brackets.append(
                    (low / denominator_high, min(ONE, high / denominator_low))
                )
            if all(high - low <= accuracy for low, high in brackets):
                return brackets
        terms *= 2


def marginal(law, groups):
    totals = {}
    for mass, group in zip(law, groups):
        totals[group] = totals.get(group, F(0)) + mass
    return tuple(totals.values())


def balance(vector):
    positive = sum(value for value in vector if value > 0)
    negative = -sum(value for value in vector if value < 0)
    if not positive or not negative:
        return tuple(F(0) for _ in vector)
    common = min(positive, negative)
    return tuple(value * common / (positive if value > 0 else negative)
                 for value in vector)


def round_node(value, subdivisions):
    if not value:
        return value
    magnitude = abs(value)
    scale = F(2) ** floor_log2(magnitude)
    index = int(subdivisions * (magnitude / scale - 1))
    node = scale * (1 + F(index, subdivisions))
    return node if value > 0 else -node


def parameters(reference, epsilon):
    alpha = epsilon / 16
    eta = alpha / (256 * ceil_log2(256 / alpha))
    bit_count = sum(mass.denominator.bit_length() for mass in reference)
    pi_zero = F(2) ** -bit_count
    divergence_floor = (eta * pi_zero) ** 2 / 2
    log_cap = bit_count + ceil_log2(1 / eta) + 1
    cutoff = alpha * divergence_floor / (4 * len(reference) * log_cap)
    subdivisions = -(-2 // eta)
    return alpha, eta, divergence_floor, cutoff, subdivisions


def test_law(reference, law, projections, epsilon):
    alpha, eta, divergence_floor, cutoff, subdivisions = parameters(
        reference, epsilon
    )
    delta = tuple(mass - base for mass, base in zip(law, reference))
    full = tuple(range(len(law)))
    if all(abs(change) <= eta * base for change, base in zip(delta, reference)):
        for groups in (full, *projections):
            projected_delta = marginal(delta, groups)
            projected_reference = marginal(reference, groups)
            quadratic = sum(change * change / base
                            for change, base in zip(projected_delta, projected_reference))
            low, high = kl_bounds(marginal(law, groups), projected_reference, 32)
            assert quadratic / (2 * (1 + eta)) <= low
            assert high <= quadratic / (2 * (1 - eta))
        return "local"

    smooth_delta = tuple((1 - eta) * change for change in delta)
    clipped = balance(tuple(change if abs(change) >= cutoff else F(0)
                            for change in smooth_delta))
    assert all(not change or abs(change) >= cutoff / 2 for change in clipped)
    rounded = balance(tuple(round_node(change, subdivisions) for change in clipped))
    assert rounded != tuple(F(0) for _ in reference)
    assert all((1 - eta) * abs(old) <= abs(new) <= abs(old) and old * new >= 0
               for old, new in zip(clipped, rounded))
    endpoint_delta = tuple(old + (new - old) / eta for old, new in zip(clipped, rounded))
    assert all(abs(end) <= abs(old) and end * old >= 0
               for end, old in zip(endpoint_delta, delta))
    paths = [law]
    for changes in (smooth_delta, clipped, rounded, endpoint_delta):
        probabilities = tuple(base + change for base, change in zip(reference, changes))
        assert sum(probabilities) == 1 and min(probabilities) >= 0
        paths.append(probabilities)
    den_low, _ = kl_bounds(law, reference, 32)
    assert den_low >= divergence_floor
    for groups in (full, *projections):
        projector = marginal(reference, groups)
        bounds = [kl_bounds(marginal(path, groups), projector, 32) for path in paths]
        for before, after in zip(bounds[:3], bounds[1:4]):
            assert max(before[1] - after[0], after[1] - before[0]) <= alpha * den_low
    for low, high in coefficients(paths[3], reference, projections, alpha):
        assert 0 <= low <= high <= 1 and high - low <= alpha
    return "far"


def test_jensen_shannon():
    checks = 0
    for weight, x_root, y_root in product(
        (F(1, 2), F(1, 13), F(1, 1 << 80)), range(9), range(9)
    ):
        if x_root == y_root:
            continue
        x, y = F(x_root * x_root), F(y_root * y_root)
        mixture = (1 - weight) * x + weight * y
        gap = ((1 - weight) * x * log_bounds(x / mixture, 32)[1] if x else F(0))
        if y:
            gap += weight * y * log_bounds(y / mixture, 32)[1]
        entropy_low = (
            -weight * log_bounds(weight, 32)[1]
            - (1 - weight) * log_bounds(1 - weight, 32)[1]
        )
        assert gap <= 12 * entropy_low * (x_root - y_root) ** 2
        checks += 1
    return checks


def main():
    checks = {"local": 0, "far": 0, "weighted Jensen–Shannon": test_jensen_shannon()}
    rare = F(1, 1 << 80)
    references = (
        (F(1, 4),) * 4,
        (F(3, 8), F(1, 8), F(1, 8), F(3, 8)),
        (rare, F(1, 2) - rare, F(1, 4), F(1, 4)),
        (F(7, 16), F(1, 16), F(1, 2)),
    )
    for reference, epsilon in product(references, (F(1), F(1, 16))):
        _, eta, _, cutoff, _ = parameters(reference, epsilon)
        projections = tuple(groups[:len(reference)] for groups in
                            ((0, 0, 1, 1), (0, 1, 0, 1)))
        for index, entry in enumerate(reference):
            # Local movements include perturbations of the rare atom.
            for sign in (-1, 1):
                neighbor = (index + 1) % len(reference)
                step = sign * min(entry, reference[neighbor]) * eta / 2
                law = list(reference)
                law[index] += step
                law[neighbor] -= step
                kind = test_law(reference, law, projections, epsilon)
                checks[kind] += 1
            # Point masses, smoothing of original zero coordinates, and a dropped tail.
            law = [F(0)] * len(reference)
            law[index] = ONE
            kind = test_law(reference, law, projections, epsilon)
            checks[kind] += 1
            neighbor = (index + 1) % len(reference)
            third = (index + 2) % len(reference)
            law = list(reference)
            law[index] += reference[neighbor] / 2 - cutoff / 4
            law[neighbor] /= 2
            law[third] += cutoff / 4
            kind = test_law(reference, law, projections, epsilon)
            checks[kind] += 1
    print(f"{sum(checks.values())} finite cases passed exact interval checks: {checks}")


if __name__ == "__main__":
    main()
