"""Replay the exact constants for the all-gate layered bound at 3707/20000."""

import json
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

certificate_dir = Path(__file__).resolve().parent / "copositive"
sys.path.insert(0, str(certificate_dir))
from verify_copos_certificates import (
    SUBSETS,
    exact_p_3fresh,
    npn_classes_k3,
    to_frac,
    verify_1layer_maj3,
    verify_2layer_maj3,
    verify_copos_4,
    verify_copos_8,
)


def two_input_kind(truth_table):
    if truth_table in (0, 15):
        return "constant"
    if truth_table in (6, 9):
        return "parity"
    if truth_table in (5, 10):
        return 0
    if truth_table in (3, 12):
        return 1
    assert truth_table.bit_count() in (1, 3)
    return "and"


def verify_shared_parent_pairs(delta, eta, credit, and_certificate):
    p_and = [delta**2, delta * (1 - delta), delta * (1 - delta), (1 - delta)**2]
    and_cost, _ = verify_copos_4(p_and, [1, 1, 2], and_certificate, "AND on two fresh inputs")
    singleton_left, singleton_right, joint = map(to_frac, and_certificate["alphas"])
    assert singleton_left == singleton_right
    assert joint >= eta**2
    assert and_cost == 2 * (singleton_left + joint)

    slice_costs = []
    for first, second in product(range(16), repeat=2):
        kinds = {two_input_kind(first), two_input_kind(second)}
        unary_coordinates = kinds.intersection({0, 1})
        if len(unary_coordinates) == 2:
            # Retain both inputs with probability eta. Each slice is a noisy
            # projection. The circuit proof also uses this case before revealing
            # the shared selector.
            slice_costs.append((True, 2 * eta))
            continue

        if "and" in kinds:
            left, right, both = singleton_left, singleton_right, joint
        else:
            left = right = Fraction(0)
            both = eta**2 if "parity" in kinds else Fraction(0)

        if 0 in unary_coordinates:
            left = max(left, eta - both)
        if 1 in unary_coordinates:
            right = max(right, eta - both)

        assert left + right + both <= 1
        assert "parity" not in kinds or both >= eta**2
        assert 0 not in unary_coordinates or left + both >= eta
        assert 1 not in unary_coordinates or right + both >= eta
        slice_costs.append((False, left + right + 2 * both))

    assert max(cost for _, cost in slice_costs) <= 2 * eta
    for (selector_a, cost_a), (selector_b, cost_b) in product(slice_costs, repeat=2):
        if selector_a or selector_b:
            other_cost = cost_b if selector_a else cost_a
            cost = 1 + eta * (eta + 2 + other_cost - 1)
        else:
            cost = eta + cost_a + cost_b
        assert cost + 2 * credit <= 2

    return max(cost for selector, cost in slice_costs if not selector)


def main():
    with (certificate_dir / "copos_certificates.json").open() as source:
        data = json.load(source)
    delta = Fraction(3707, 20000)
    rho = 1 - 2 * delta
    eta = rho**2
    credit = Fraction(3, 100)

    classes = npn_classes_k3()
    assert len(classes) == 14 and sum(map(len, classes.values())) == 256
    one_layer = data["theorem2_layered_all256"]["copos_certs"]
    assert set(map(int, one_layer)) == classes.keys() - {23}
    nonmajority_costs = []
    for representative, original in one_layer.items():
        certificate = original.copy()
        if representative in {"1", "7"}:
            alphas = [to_frac(pair) * Fraction(997, 1000) for pair in original["alphas"]]
            certificate["alphas"] = [(alpha.numerator, alpha.denominator) for alpha in alphas]
        p = exact_p_3fresh(int(representative), delta)
        cost, _ = verify_copos_8(p, list(map(len, SUBSETS)), certificate, representative)
        nonmajority_costs.append(cost)

    two_layer = data["theorem3_layered_maj3"]
    probability = Fraction(3, 2) * rho * (1 - eta)
    cost_1, parent_probability, triple_probability = verify_1layer_maj3(delta, probability)
    cost_2 = verify_2layer_maj3(delta, list(map(to_frac, two_layer["s_2layer"])))
    max_other_cost = max(nonmajority_costs)
    max_slice_cost = verify_shared_parent_pairs(delta, eta, credit, two_layer["cert_2fresh_and2"])

    assert 2 * eta + credit < 1
    assert Fraction(7, 3) * eta + credit < 1
    assert cost_2 < 1
    assert cost_1 - 1 < parent_probability * (1 - max_other_cost)
    assert cost_1 - 1 < credit * parent_probability
    assert cost_1 - 1 < 2 * credit * triple_probability
    assert (cost_1 - 1) * (1 + parent_probability) < 2 * credit * parent_probability**2

    print(f"Verified layered noise bound {delta} with exact rational arithmetic")
    print(f"Maximum three-input nonmajority cost = {max_other_cost}")
    print(f"Maximum conditional cost without a selector on distinct coordinates = {max_slice_cost}")
    print("Checked 14 gate classes, 512 depth-two inputs, and 65,536 shared-parent cases.")


if __name__ == "__main__":
    main()
