"""Exact finite checks for translation subgroups of perfect 4-hash codes."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def parity(value):
    return value.bit_count() % 2


def planes(dimension):
    return {frozenset((a, b, a ^ b))
            for a, b in combinations(range(1, 2 ** dimension), 2)}


def coordinate_masks(dimension, polynomial, order):
    """Return the orbit of span(1,X) under multiplication by X."""
    def multiply_by_x(value):
        shifted = value << 1
        return shifted ^ polynomial if shifted >= 2 ** dimension else shifted

    a, b = 1, 2
    masks = []
    for _ in range(order):
        masks.append((a, b))
        a, b = multiply_by_x(a), multiply_by_x(b)
    assert (a, b) == (1, 2)
    assert len({frozenset((a, b, a ^ b)) for a, b in masks}) == order
    return masks


def encode(message, masks):
    return tuple(parity(a & message) | (parity(b & message) << 1) for a, b in masks)


def check_quadruples(code):
    for four in combinations(code, 4):
        assert any(len(set(column)) == 4 for column in zip(*four))
    return comb(len(code), 4)


def check_dual_planes(dimension, masks):
    selected = [frozenset((a, b, a ^ b)) for a, b in masks]
    if dimension == 3:
        tests = [frozenset()]
    elif dimension == 4:
        tests = [frozenset((p,)) for p in range(1, 2 ** dimension)]
    else:
        assert dimension == 5
        tests = planes(dimension)

    checked = 0
    for r in range(1, 2 ** dimension):
        hyperplane = {v for v in range(1, 2 ** dimension) if not parity(r & v)}
        local_planes = [line for line in selected if line <= hyperplane]
        for test in tests:
            if test <= hyperplane:
                assert any(not (line & test) for line in local_planes)
                checked += 1
    return checked


def check_cosets(dimension, subgroup_dim, representatives, masks):
    subgroup = set(range(2 ** subgroup_dim))
    messages = {c ^ h for c, h in product(representatives, subgroup)}
    encoded = {v: encode(v, masks) for v in messages}
    zero = encoded[0]
    rank_sizes = [len({encoded[h][i] for h in subgroup})
                  for i in range(len(masks))]
    checked = 0
    for r in subgroup - {0}:
        keep = [i for i, r_value in enumerate(encoded[r])
                if r_value == 0 and rank_sizes[i] > 1]
        for a in subgroup - {0, r}:
            weight = sum(encoded[a][i] != 0 for i in keep)
            assert len(messages) <= 4 * 2 ** weight
            checked += 1
        if subgroup_dim >= 3:
            orbit_reps = [v for v in messages if v < (v ^ r)]
            for x, y in combinations(orbit_reps, 2):
                distance = sum(encoded[x][i] != encoded[y][i] for i in keep)
                assert distance >= subgroup_dim - 2
                checked += 1

    for r, a in product(subgroup - {0}, repeat=2):
        if r == a:
            continue
        indices = [i for i, (r_value, a_value) in enumerate(zip(encoded[r], encoded[a]))
                   if r_value == 0 and a_value != 0]

        def project(word):
            return tuple(int(word[i] not in (0, encoded[a][i])) for i in indices)

        fibers = {}
        for message, word in encoded.items():
            fibers.setdefault(project(word), set()).add(message)
        assert project(zero) in fibers
        assert len(fibers) == len(messages) // 4
        for fiber in fibers.values():
            x = min(fiber)
            assert fiber == {x, x ^ a, x ^ r, x ^ a ^ r}
        assert 4 * 2 ** len(indices) >= len(messages)
        checked += 1

    if subgroup_dim >= 3:
        # Remove one point from every coset and verify direct completion.
        dense = messages - set(representatives)
        completed = set()
        for c in range(0, 2 ** dimension, 2 ** subgroup_dim):
            coset = {c ^ h for h in subgroup}
            if 4 * len(dense & coset) > 3 * len(subgroup):
                completed.update(coset)
        assert completed == messages
        for four in combinations(completed, 4):
            candidates = [t for t in subgroup if all((w ^ t) in dense for w in four)]
            assert candidates
            shifted = [encoded[w ^ candidates[0]] for w in four]
            assert any(len(set(column)) == 4 for column in zip(*shifted))
            checked += 1

    return checked


def check_pair_counts():
    checked = 0
    for h in range(2, 8):
        size = 2 ** h
        pair_count = (size - 1) * (size - 2)
        for rank in (0, 1, 2):
            mask = (1 << rank) - 1
            count = sum((r & mask) == 0 and (a & mask) != 0
                        for r, a in product(range(1, size), repeat=2) if r != a)
            expected = (Fraction(0), Fraction(size, 4 * (size - 1)),
                        Fraction(3 * size * (size - 4), 16 * (size - 1) * (size - 2)))
            assert Fraction(count, pair_count) == expected[rank]
            if h >= 3:
                assert expected[rank] <= Fraction(2, 7)
            checked += 1

    # Exactly three quarters density need not preserve perfection.
    example = [(0, 0), (1, 0), (0, 1)]
    assert check_quadruples(example) == 0
    assert all(len(set(column)) < 4 for column in zip(*example, (1, 1)))
    return checked


def main():
    masks3 = [tuple(sorted(line)[:2]) for line in planes(3)]
    masks4 = coordinate_masks(4, 0b10011, 15)
    masks5 = [
        (3, 28), (5, 24), (1, 20), (5, 10), (13, 23), (1, 18), (14, 20),
        (15, 22), (9, 18), (2, 17), (1, 16), (10, 19), (2, 28), (11, 17),
        (13, 21), (9, 23), (11, 22), (15, 23), (11, 16), (4, 16), (13, 18),
        (6, 8), (12, 21), (2, 25), (6, 10), (3, 4), (1, 8),
    ]
    dual_checks = 0
    quadruple_checks = 0
    for h, masks in ((3, masks3), (4, masks4), (5, masks5)):
        code = [encode(v, masks) for v in range(2 ** h)]
        assert len(set(code)) == 2 ** h
        dual_checks += check_dual_planes(h, masks)
        quadruple_checks += check_quadruples(code)

    coset_checks = check_cosets(4, 2, (0, 4, 8), masks4)
    coset_checks += check_cosets(5, 3, (0, 8, 16), masks5)
    coset_checks += check_cosets(5, 4, (0, 16), masks5)
    count_checks = check_pair_counts()
    print(f"{dual_checks:,} dual checks, {quadruple_checks:,} quadruple checks, "
          f"{coset_checks:,} coset checks, and {count_checks} rank counts passed")


if __name__ == "__main__":
    main()
