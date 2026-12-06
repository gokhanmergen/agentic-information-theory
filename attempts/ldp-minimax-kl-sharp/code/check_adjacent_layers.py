"""Exact checks for the subset-selection Fisher formulas and four-symbol bounds."""

from fractions import Fraction as F
from itertools import combinations
from math import comb


def directional_information(e, size, p, direction):
    k = len(p)
    delta = e - 1
    normalizer = comb(k, size) + delta * comb(k - 1, size - 1)
    return sum(
        (delta * sum(direction[i] for i in subset)) ** 2
        / (normalizer * (1 + delta * sum(p[i] for i in subset)))
        for subset in combinations(range(k), size)
    )


def vertex_eigenvalues(k, e, size):
    delta = e - 1
    product = size * (k - size)
    base = delta**2 * product / (e * (k - 1))
    contrast = base / (k - 2) * ((k - 1) * (e + 1) / (k + delta * size) - 1)
    radial = base / k
    return contrast, radial


def check_vertex_formula_and_hull():
    checks = 0
    budgets = tuple(map(F, ["101/100", "6/5", "41/25", "2", "4", "38", "100"]))
    for k in range(3, 61):
        for e in budgets:
            pairs = {s: vertex_eigenvalues(k, e, s) for s in range(1, k)}
            if k <= 11:
                p = [1] + [0] * (k - 1)
                contrast = [0, 1, -1] + [0] * (k - 3)
                radial = [1 - k] + [1] * (k - 1)
                for s, (a, b) in pairs.items():
                    assert directional_information(e, s, p, contrast) == 2 * a
                    assert directional_information(e, s, p, radial) == k * (k - 1) * b
                    checks += 2

            half = k // 2
            for s in range(half + 1, k):
                a, b = pairs[s]
                ac, bc = pairs[k - s]
                assert a < ac and b == bc
                checks += 1
            for s in range(1, half - 1):
                a, b = pairs[s]
                an, bn = pairs[s + 1]
                al, bl = pairs[s + 2]
                assert b < bn < bl
                assert (an - a) * (bl - bn) > (al - an) * (bn - b)
                checks += 1
    return checks


def check_four_symbol_bounds():
    checks = 0
    budgets = [F(i, 30) for i in range(31, 181)] + [F(10), F(38), F(100)]
    for e in budgets:
        delta = e - 1
        a1 = delta**2 * (e + 1) / (e * (e + 3))
        a2 = 2 * delta**2 / (3 * e)
        g1 = delta**2 / (e + 2)
        g2 = 4 * delta**2 / ((e + 2) * (2 * e + 1))
        vertex = [1, 0, 0, 0]
        center = [F(1, 3), F(1, 3), F(1, 3), 0]
        assert directional_information(e, 1, vertex, [-1, 1, 0, 0]) == a1
        assert directional_information(e, 2, vertex, [-1, 1, 0, 0]) == a2
        assert directional_information(e, 2, center, [-F(1, 3)] * 3 + [1]) == g2
        assert 4 * a1 < 9 * g1
        checks += 4
        if e <= 4:
            assert 4 * a2 <= 9 * g2
            checks += 1
        else:
            max_pair_weight = 6 / ((e + 2) * (e - 3))
            assert 0 < max_pair_weight < 1
            assert (1 - max_pair_weight) * a1 + max_pair_weight * a2 == g1
            assert 4 * g1 < 9 * ((1 - max_pair_weight) * g1 + max_pair_weight * g2)
            checks += 3
    e = F(38)
    assert (e + 2) * (2 * e + 1) > 81 * e
    return checks + 1


if __name__ == "__main__":
    vertex_checks = check_vertex_formula_and_hull()
    four_symbol_checks = check_four_symbol_bounds()
    print(f"{vertex_checks:,} vertex checks and {four_symbol_checks:,} four-symbol checks passed")
