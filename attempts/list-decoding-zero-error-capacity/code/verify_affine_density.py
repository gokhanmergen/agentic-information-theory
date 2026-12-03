"""Exact checks for the affine-density and puncturing attempt."""

from fractions import Fraction
from itertools import combinations, product


GENERATORS = (
    ("11111111101000", "00011122210100", "11101201220010", "01221211200001"),
    ("11111111101000", "00011112210100", "01211121220010", "10001220110001"),
    ("11111111101000", "00011112210100", "11202221220010", "02010121020001"),
)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def contains_cap(dimension, size):
    """Search caps containing zero, which suffices by translation."""
    points = list(product(range(3), repeat=dimension))

    def extend(chosen, pool):
        if len(chosen) == size:
            return True
        for i, x in enumerate(pool):
            if len(chosen) + len(pool) - i < size:
                break
            forbidden = {tuple((-a - b) % 3 for a, b in zip(x, y)) for y in chosen}
            remaining = [y for y in pool[i + 1:] if y not in forbidden]
            if extend(chosen + [x], remaining):
                return True
        return False

    return extend([points[0]], points[1:])


def verify_punctures(rows):
    messages = list(product(range(3), repeat=4))
    directions = [v for v in messages[1:] if next(t for t in v if t) == 1]
    columns = [tuple(map(int, column)) for column in zip(*rows)]
    words = [tuple(dot(v, column) for column in columns) for v in messages]
    all_positions = (1 << len(columns)) - 1
    supports = [
        sum(1 << i for i, symbol in enumerate(word) if symbol)
        for word in words
    ]

    def rainbow_positions(x, y):
        return sum(
            1 << i
            for i, (a, b) in enumerate(zip(x, y))
            if a and b and a != b
        )

    # On any of these linear codes, translation reduces triples to {0,x,y}.
    rainbow = {
        (i, j): rainbow_positions(words[i], words[j])
        for i, j in combinations(range(1, len(words)), 2)
    }
    assert len(set(words)) == 81 and all(rainbow.values())
    plane_constraints = []
    for v in directions:
        nonzero = [i for i in range(1, len(messages)) if dot(v, messages[i]) == 0]
        assert len(nonzero) == 26
        plane_constraints.append({rainbow[pair] for pair in combinations(nonzero, 2)})

    for num_deleted in (1, 2, 3):
        exact = []
        for deleted in combinations(range(len(columns)), num_deleted):
            mask = all_positions ^ sum(1 << i for i in deleted)
            retained = [support & mask for support in supports]
            assert all(retained[1:])  # Puncturing is injective.
            max_fiber = max(sum(s & ~t == 0 for s in retained) for t in retained[1:])
            if num_deleted in (1, 2):
                # |U_v| = 9 or 27 certifies the corresponding upper bound.
                if max_fiber != 3 ** (num_deleted + 1):
                    continue
                # The indicated coordinates are binary on the retained subcode.
                target = 54 if num_deleted == 1 else 36
                assert sum(all(word[i] != 0 for i in deleted) for word in words) == target
            else:
                # A full-support word gives U_v = V and the upper bound of 27.
                if max_fiber != 81:
                    continue
                # One message hyperplane still maps to a trifferent code.
                assert any(all(r & mask for r in constraints)
                           for constraints in plane_constraints)
            exact.append(deleted)
        yield len(exact), exact[0]


def main():
    assert contains_cap(2, 4) and not contains_cap(2, 5)
    assert contains_cap(3, 9) and not contains_cap(3, 10)
    # The monomial bound uses gamma^3 = (7/12)^3 * 4.
    assert Fraction(7, 12)**3 * 4 < Fraction(15, 16)**3
    # exp(9/8) > 3 by the first five terms of its power series.
    x = Fraction(9, 8)
    assert 1 + x + x*x/2 + x**3/6 + x**4/24 > 3
    rate = Fraction(26, 75) + Fraction(132, 10_000)
    assert 2**rate.denominator < 3**(rate.denominator - rate.numerator)
    print(f"Exact constant comparison passes: {rate} * log2(3) < log2(3/2)")
    counts = []
    for i, rows in enumerate(GENERATORS, 1):
        results = list(verify_punctures(rows))
        counts.append(tuple(count for count, _ in results))
        print(f"Generator {i}: {results} (count, first deletion in zero-based coordinates)")
    assert counts == [(14, 33, 13), (14, 30, 12), (14, 30, 12)]


if __name__ == "__main__":
    main()
