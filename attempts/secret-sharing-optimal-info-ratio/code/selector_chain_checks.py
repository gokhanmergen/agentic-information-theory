#!/usr/bin/env python3
"""Exact finite checks for the matching-selector entropy chain proofs."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product


DEALER = frozenset({"S"})


def coeffs(terms):
    result = defaultdict(Fraction)
    for coalition, coefficient in terms:
        if coalition:
            result[coalition] += coefficient
    return {coalition: value for coalition, value in result.items() if value}


def entropy(group, given=frozenset()):
    return [(group | given, 1), (given, -1)]


def scale(terms, amount):
    return [(group, amount * coefficient) for group, coefficient in terms]


def mutual(left, right, given):
    return entropy(left, given) + scale(entropy(left, given | right), -1)


def instance(matchings, bundle_indices):
    size = len(matchings[0])
    x = tuple(frozenset({f"X{i}"}) for i in range(size))
    y = tuple(frozenset({f"Y{i}"}) for i in range(size))
    bundles = tuple(frozenset(f"H{i}" for i in bundle) for bundle in bundle_indices)

    def authorized(coalition):
        return any(
            bundle <= coalition
            and all((x[i] | y[j]) & coalition for i, j in enumerate(matching))
            for matching, bundle in zip(matchings, bundles)
        )

    return x, y, bundles, authorized


def check_charge(authorized, given, *completions):
    assert not authorized(given)
    assert all(authorized(given | completion) for completion in completions)


def check_data_bound(matchings, bundle_indices):
    """Replay the data-only decomposition before inserting its individual bounds."""
    x_side, y_side, bundles, authorized = instance(matchings, bundle_indices)
    prefix = [frozenset()]
    fresh = []
    for bundle in bundles:
        fresh.append(not bundle <= prefix[-1])
        prefix.append(prefix[-1] | bundle)

    lhs, rhs = [], []
    checks = 0
    for first, second, reverse in ((x_side, y_side, False), (y_side, x_side, True)):
        side = frozenset.union(*first)
        for pivot, x in enumerate(first):
            others = side - x
            partners = [
                second[matching.index(pivot) if reverse else matching[pivot]]
                for matching in matchings
            ]
            y = partners[0]
            given = others | bundles[0]
            check_charge(authorized, given, x, y)
            checks += 1
            lhs += entropy(x) + entropy(y)
            rhs += entropy(x) + scale(entropy(x, given), -1)
            rhs += entropy(y) + scale(entropy(y, given), -1)
            rhs += mutual(x, y, given)
            if len(bundles) == 1:
                check_charge(authorized, given, y)
                rhs += entropy(x | y, given)
                checks += 1
                continue

            for index in range(1, len(bundles) - 1):
                y, bundle = partners[index], bundles[index]
                given = others | prefix[index]
                rhs += mutual(y, bundle, given) + mutual(x, bundle, given | y)
                if fresh[index]:
                    check_charge(authorized, given | y, bundle, x)
                    checks += 1
                else:
                    assert authorized(given | y)

            y = partners[-1]
            given = others | prefix[-2]
            check_charge(authorized, others | prefix[-1], y)
            rhs += entropy(y, given) + entropy(x, given | y)
            checks += 1
            if fresh[-1]:
                check_charge(authorized, given | y, x)
                checks += 1
            else:
                assert authorized(given | y)

    assert coeffs(lhs) == coeffs(rhs)
    assert checks == 2 * len(x_side) * (1 + sum(fresh))
    return checks


def check_fractional_bound(matchings, weights, balanced=False):
    bundles_spec = tuple((index,) for index in range(len(matchings)))
    x_side, y_side, bundles, authorized = instance(matchings, bundles_spec)
    size = len(x_side)
    x_all, y_all = frozenset.union(*x_side), frozenset.union(*y_side)
    total = sum(weights)
    probabilities = [Fraction(weight, total) for weight in weights]
    assert 0 < total <= size

    distribution = {}
    for i, j in product(range(size), repeat=2):
        marked = [weight if matching[i] == j else 0 for weight, matching in zip(weights, matchings)]
        remaining = 1 - sum(marked)
        assert remaining >= 0
        distribution[i, j] = [mass + p * remaining for mass, p in zip(marked, probabilities)]
        assert sum(distribution[i, j]) == 1
    for i in range(size):
        for s, p in enumerate(probabilities):
            assert sum(distribution[i, j][s] for j in range(size)) == size * p
            assert sum(distribution[j, i][s] for j in range(size)) == size * p

    chain, slack = [], []
    orders = tuple(permutations(range(size)))
    checks = 0
    joint_weight = Fraction(1, size * len(orders))
    for i, x in enumerate(x_side):
        others = x_all - x
        for order in orders:
            earlier = frozenset()
            for j in order:
                y = y_side[j]
                for s, bundle in enumerate(bundles):
                    weight = distribution[i, j][s] * joint_weight
                    given = others | earlier | bundle
                    if weights[s] and matchings[s][i] == j:
                        check_charge(authorized, given, x, y)
                        checks += 1
                    chain += scale(
                        mutual(y, bundle, others | earlier) + mutual(y, x, given),
                        weight,
                    )
                    if balanced and weight:
                        slack += scale(
                            mutual(y, bundle, others | earlier) + mutual(y, x, given | DEALER),
                            weight,
                        )
                earlier |= y

    aggregate = []
    for x in x_side:
        aggregate += scale(mutual(x, y_all, x_all - x), Fraction(1, size))
    for bundle, probability in zip(bundles, probabilities):
        aggregate += scale(mutual(y_all, bundle, x_all), probability)
        check_charge(authorized, x_all | y_all, bundle)
        checks += 1
    assert coeffs(chain) == coeffs(aggregate)

    if balanced:
        left = scale(entropy(DEALER), -(size + 1))
        data = x_all | y_all
        for x in x_side:
            left += scale(entropy(x), Fraction(1, size))
            slack += scale(
                mutual(x, x_all - x, frozenset()) + entropy(x, (x_all - x) | y_all),
                Fraction(1, size),
            )
        for bundle in bundles:
            left += scale(entropy(bundle), Fraction(1, size))
            slack += scale(
                mutual(bundle, x_all, frozenset()) + entropy(bundle, data | DEALER),
                Fraction(1, size),
            )

        # Eliminate H(A,S) using H(A,S) = H(A) + 1_{A forbidden} H(S).
        eliminated = []
        for group, coefficient in scale(left, -1) + slack:
            if DEALER <= group:
                remaining = group - DEALER
                eliminated.append((remaining, coefficient))
                if not authorized(remaining):
                    eliminated.append((DEALER, coefficient))
            else:
                eliminated.append((group, coefficient))
        assert not coeffs(eliminated)

    return checks


def main():
    data_instances = data_checks = fractional_instances = fractional_checks = 0
    for size in range(1, 4):
        all_matchings = tuple(permutations(range(size)))
        for count in range(1, size + 1):
            for family in combinations(all_matchings, count):
                if any(len(set(column)) != count for column in zip(*family)):
                    continue
                data_checks += check_data_bound(family, tuple((i,) for i in range(count)))
                data_instances += 1
                fractional_checks += check_fractional_bound(family, (1,) * count, count == size)
                fractional_instances += 1

    klein = tuple(tuple(i ^ s for i in range(4)) for s in range(4))
    fractional_checks += check_fractional_bound(klein, (1,) * 4, balanced=True)
    fractional_instances += 1
    # Triangle plus a pendant edge, then two disconnected paths.
    cases = (
        ((0, 1), (0, 2), (1, 2), (2, 3)),
        ((0, 1), (1, 2), (3, 4), (4, 5)),
    )
    for bundles in cases:
        fresh_counts = set()
        for order in permutations(bundles):
            data_checks += check_data_bound(klein, order)
            data_instances += 1
            seen = set()
            fresh = 0
            for pair in order:
                fresh += not set(pair) <= seen
                seen.update(pair)
            fresh_counts.add(fresh)
        assert max(fresh_counts) == (3 if bundles == cases[0] else 4)
    data_checks += check_data_bound(klein, tuple((i,) for i in range(4)))
    data_instances += 1

    # Each pair of matchings overlaps but every edge is used at most twice.
    overlap = ((0, 1, 2, 3), (0, 2, 3, 1), (1, 2, 0, 3))
    assert all(any(i == j for i, j in zip(a, b)) for a, b in combinations(overlap, 2))
    fractional_checks += check_fractional_bound(overlap, (Fraction(1, 2),) * 3)
    fractional_checks += check_fractional_bound(overlap, (Fraction(1, 4), Fraction(3, 4), 0))
    fractional_instances += 2
    print(f"Data chains: {data_instances} instances, {data_checks} exact charge checks.")
    print(f"Fractional chains: {fractional_instances} instances, {fractional_checks} exact charge checks.")
    for prime in (3, 5, 7, 11, 13):
        family = [
            {(x, (s * x + s * s) % prime) for x in range(prime)}
            for s in range(1, prime)
        ]
        assert all(len({y for _, y in matching}) == prime for matching in family)
        assert all(len(first & second) == 1 for first, second in combinations(family, 2))
        multiplicities = Counter(edge for matching in family for edge in matching)
        assert max(multiplicities.values()) == 2
    print("All symbolic entropy identities, balanced slack checks, and five affine examples passed.")


if __name__ == "__main__":
    main()
