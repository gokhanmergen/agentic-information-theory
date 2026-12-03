"""Exact algebra checks for the finite-block exact-common-information attempt."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod


def endpoints(edge):
    x, y = edge
    return (0, x), (1, y)


def stars(table):
    incident = defaultdict(set)
    for edge in table:
        for vertex in endpoints(edge):
            incident[vertex].add(edge)
    return incident


def make_source(weights, multipliers):
    return {
        edge: weight * sum(multipliers.get(v, 0) for v in endpoints(edge))
        for edge, weight in weights.items()
    }


def check_certificate(source, weights, multipliers, expected):
    assert sum(source.values()) == 1
    assert all(mass > 0 for mass in source.values())
    assert all(weight > 0 for weight in weights.values())
    assert all(multiplier >= 0 for multiplier in multipliers.values())
    assert source == make_source(weights, multipliers)
    incident = stars(source)
    flat = set()
    for vertex, edges in incident.items():
        mass = sum(weights[edge] for edge in edges)
        assert mass <= 1
        assert multipliers.get(vertex, 0) * (1 - mass) == 0
        if mass == 1 and len({weights[edge] / source[edge] for edge in edges}) == 1:
            flat.add(vertex)

    checked = set()
    component_outcomes = []
    for start in incident:
        if start in checked:
            continue
        component = set()
        pending = [start]
        while pending:
            vertex = pending.pop()
            if vertex in component:
                continue
            component.add(vertex)
            for edge in incident[vertex]:
                pending.extend(endpoints(edge))
        checked.update(component)
        passes = []
        for side in (0, 1):
            masses = {
                v: sum(source[e] for e in incident[v])
                for v in component
                if v[0] == side
            }
            candidate = {
                e: source[e] / masses[endpoints(e)[side]]
                for v in masses
                for e in incident[v]
            }
            passed = all(
                sum(candidate[e] for e in incident[v]) <= 1
                for v in component
                if v[0] != side
            )
            assert passed == all(v in flat for v in masses)
            if passed:
                assert all(weights[e] == value for e, value in candidate.items())
            passes.append(passed)
        component_outcomes.append(tuple(passes))
    assert component_outcomes == expected


def check_erasure_cases():
    checked = 0
    for size in range(2, 7):
        erase = size
        for i in range(1, 4 * size):
            epsilon = Fraction(i, 4 * size)
            source = {
                (x, y): (epsilon if y == erase else 1 - epsilon) / size
                for x in range(size)
                for y in (x, erase)
            }
            if epsilon <= Fraction(1, size):
                weights = {edge: mass * size for edge, mass in source.items()}
                multipliers = {(0, x): Fraction(1, size) for x in range(size)}
            else:
                weights = {
                    (x, y): Fraction(1, size) if y == erase else Fraction(size - 1, size)
                    for x, y in source
                }
                input_mass = (1 - epsilon) / (size - 1)
                multipliers = {(0, x): input_mass for x in range(size)}
                multipliers[1, erase] = epsilon - input_mass
            check_certificate(source, weights, multipliers, [(epsilon * size <= 1, False)])
            checked += 1

    for erase_weights in [(Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)),
                          (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4))]:
        weights = {
            (x, y): weight if y == 3 else 1 - weight
            for x, weight in enumerate(erase_weights)
            for y in (x, 3)
        }
        for erasure_mass in (Fraction(0), Fraction(1, 3)):
            multipliers = {
                (0, x): base * (1 - erasure_mass)
                for x, base in enumerate((Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)))
            }
            multipliers[1, 3] = erasure_mass
            source = make_source(weights, multipliers)
            check_certificate(source, weights, multipliers, [(erasure_mass == 0, False)])
            checked += 1

    weights = {(0, 0): Fraction(1, 3), (0, 1): Fraction(2, 3),
               (1, 2): Fraction(3, 5), (2, 2): Fraction(2, 5)}
    multipliers = {(0, 0): Fraction(1, 4), (1, 2): Fraction(3, 4)}
    check_certificate(make_source(weights, multipliers), weights, multipliers,
                      [(True, False), (False, True)])
    checked += 1

    weights = {edge: Fraction(1, 2) for edge in ((0, 0), (0, 1), (1, 1),
                                                 (1, 2), (2, 2), (2, 0))}
    for counts in product((1, 2), repeat=6):
        vertices = [(side, letter) for side in (0, 1) for letter in range(3)]
        multipliers = {v: Fraction(k, sum(counts)) for v, k in zip(vertices, counts)}
        left_passes = len(set(counts[3:])) == 1
        right_passes = len(set(counts[:3])) == 1
        check_certificate(make_source(weights, multipliers), weights, multipliers,
                          [(left_passes, right_passes)])
        checked += 1
    return checked


def type_key(block):
    vx = Counter((v, x) for v, x, _ in block)
    vy = Counter((v, y) for v, _, y in block)
    return tuple(sorted(vx.items())), tuple(sorted(vy.items()))


def check_rectangular_types():
    # This source has positive 2-by-2 rectangles. Its restriction to each
    # displayed rectangle is product, and the rest is filled by singletons.
    rectangles = [{0, 1}, {1, 2}]
    cells = {edge for letters in rectangles for edge in product(letters, repeat=2)}
    raw = {(x, y): (x + 1) * (y + 2) for x, y in cells}
    source = {edge: Fraction(value, sum(raw.values())) for edge, value in raw.items()}
    triple = {}
    residual = source.copy()
    for v, letters in enumerate(rectangles):
        for x, y in product(letters, repeat=2):
            triple[v, x, y] = source[x, y] / 2
            residual[x, y] -= triple[v, x, y]
    for v, ((x, y), mass) in enumerate(sorted(residual.items()), start=len(rectangles)):
        if mass:
            triple[v, x, y] = mass

    tested = 0
    for n in (1, 2, 3):
        groups = defaultdict(list)
        for block in product(triple, repeat=n):
            v, x, y = map(tuple, zip(*block))
            groups[type_key(block), v].append((x, y, prod(triple[z] for z in block)))

        invariants = {}
        reconstructed = defaultdict(Fraction)
        for (key, _), group in groups.items():
            xs = {x for x, _, _ in group}
            ys = {y for _, y, _ in group}
            assert {(x, y) for x, y, _ in group} == set(product(xs, ys))
            assert len({mass for _, _, mass in group}) == 1
            target = {prod(source[z] for z in zip(x, y)) for x, y, _ in group}
            assert len(target) == 1
            value = (len(group), target.pop())
            assert value == invariants.setdefault(key, value)
            for x, y, mass in group:
                reconstructed[x, y] += mass
            tested += 1

        for edge_block in product(source, repeat=n):
            assert reconstructed[tuple(zip(*edge_block))] == prod(source[z] for z in edge_block)
    return tested


if __name__ == "__main__":
    print(f"Star certificates and attainment tests: {check_erasure_cases()}")
    print(f"Conditional rectangle checks and target reconstruction: {check_rectangular_types()}")
