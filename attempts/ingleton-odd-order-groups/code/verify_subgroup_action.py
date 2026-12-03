"""Exact finite checks for the subgroup action and Ingleton ratio."""

from fractions import Fraction
from itertools import combinations, permutations, product


def table_from_elements(elements, multiply):
    index = {element: i for i, element in enumerate(elements)}
    return [tuple(index[multiply(a, b)] for b in elements) for a in elements]


def cyclic_wreath_three():
    vectors = list(product(range(3), repeat=3))
    elements = list(product(vectors, range(3)))

    def multiply(left, right):
        a, shift = left
        b, other_shift = right
        vector = tuple((a[i] + b[(i - shift) % 3]) % 3 for i in range(3))
        return vector, (shift + other_shift) % 3

    return table_from_elements(elements, multiply)


def scalar_semidirect(modulus, scalar, order):
    elements = list(product(range(modulus), range(modulus), range(order)))
    assert pow(scalar, order, modulus) == 1

    def multiply(left, right):
        x, y, power = left
        a, b, other_power = right
        scale = pow(scalar, power, modulus)
        return (
            (x + scale * a) % modulus,
            (y + scale * b) % modulus,
            (power + other_power) % order,
        )

    return table_from_elements(elements, multiply)


def symmetric_five():
    elements = list(permutations(range(5)))
    return table_from_elements(elements, lambda a, b: tuple(a[i] for i in b))


def element_indices(mask):
    while mask:
        lowest_bit = mask & -mask
        yield lowest_bit.bit_length() - 1
        mask ^= lowest_bit


def generated_subgroup(table, generators):
    elements = [0]
    mask = 1
    for left in elements:
        for generator in generators:
            right = table[left][generator]
            bit = 1 << right
            if not mask & bit:
                mask |= bit
                elements.append(right)
    return mask


def all_subgroups(table):
    generators = {1: ()}
    subgroups = [1]
    universe = (1 << len(table)) - 1
    for subgroup in subgroups:
        remaining = universe ^ subgroup
        members = tuple(element_indices(subgroup))
        while remaining:
            generator = (remaining & -remaining).bit_length() - 1
            for member in members:
                remaining &= ~(1 << table[generator][member])
            extended_generators = (*generators[subgroup], generator)
            extended = generated_subgroup(table, extended_generators)
            if extended not in generators:
                generators[extended] = extended_generators
                subgroups.append(extended)
    return subgroups


def maximum_ingleton_ratio(subgroups):
    orders = {subgroup: subgroup.bit_count() for subgroup in subgroups}
    maximum = Fraction(1)
    checked = 0
    for first, second in combinations(subgroups, 2):
        shared = first & second
        product_size = orders[first] * orders[second] // orders[shared]
        weights = []
        for third in subgroups:
            first_size = orders[first & third]
            second_size = orders[second & third]
            shared_size = orders[shared & third]
            weights.append((first_size * second_size // shared_size, third))
        weights.sort(reverse=True)
        for i, (weight, third) in enumerate(weights):
            if weight * weight <= product_size:
                break
            for j in range(i + 1, len(weights)):
                other_weight, fourth = weights[j]
                numerator = weight * other_weight
                if numerator <= product_size:
                    break
                checked += 1
                denominator = product_size * orders[third & fourth]
                if numerator * maximum.denominator > denominator * maximum.numerator:
                    maximum = Fraction(numerator, denominator)
    return maximum, checked


def subgroup_action_quotient(table, subgroups):
    inverses = [row.index(0) for row in table]
    commutators = {
        table[table[table[a][b]][inverses[a]]][inverses[b]]
        for a, b in product(range(len(table)), repeat=2)
    }
    derived = generated_subgroup(table, commutators)
    derived_subgroups = [tuple(element_indices(h)) for h in subgroups if h & derived == h]
    kernel_size = sum(
        all(
            all(table[table[g][h]][inverses[g]] in subgroup for h in subgroup)
            for subgroup in derived_subgroups
        )
        for g in range(len(table))
    )
    return derived.bit_count(), len(table) // kernel_size


def main():
    cases = [
        ("C3 wr C3", cyclic_wreath_three(), (9, 3), Fraction(1)),
        ("(C8)^2 rtimes C2 (scalar 3)", scalar_semidirect(8, 3, 2), (16, 1), Fraction(1)),
        ("(C9)^2 rtimes C3 (scalar 4)", scalar_semidirect(9, 4, 3), (9, 1), Fraction(1)),
        ("S5", symmetric_five(), (60, 120), Fraction(16, 15)),
    ]
    for name, table, expected_action, expected_ratio in cases:
        subgroups = all_subgroups(table)
        action = subgroup_action_quotient(table, subgroups)
        maximum, checked = maximum_ingleton_ratio(subgroups)
        assert action == expected_action, (name, action)
        assert maximum == expected_ratio, (name, maximum)
        print(
            f"{name}: group={len(table)}, subgroups={len(subgroups)}, "
            f"derived={action[0]}, action={action[1]}, checked={checked}, max={maximum}"
        )


if __name__ == "__main__":
    main()
