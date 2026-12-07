"""Exact checks for the split-apex pentagon bounds. Python standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def pentagon_edge(a, b):
    return (a - b) % 5 in (1, 4)


def independent(words, edge, alphabet_size):
    assert words and len(words) == len(set(words))
    assert all(len(word) == 3 and all(0 <= x < alphabet_size for x in word) for word in words)
    for left, right in combinations(words, 2):
        assert any(a != b and not edge(a, b) for a, b in zip(left, right))
    return comb(len(words), 2)


def triples(line):
    return [tuple(map(int, word)) for word in line.split()]


def verify_pentagon_cubes():
    delta = F(1, 10**7)
    c_bounds = (F(4472135954, 10**10), F(4472135956, 10**10))
    phi_bounds = (F(16180339887, 10**10), F(16180339889, 10**10))
    c_lo, c_hi = c_bounds
    phi_lo, phi_hi = phi_bounds
    assert 5 * c_lo**2 < 1 < 5 * c_hi**2
    assert 1 < phi_lo and phi_lo**2 - phi_lo < 1 < phi_hi**2 - phi_hi
    corners = tuple(product(c_bounds, phi_bounds))
    assert (1 + c_hi) / (1 - c_hi / (1 + c_hi) - delta) < 3
    assert (1 + 1 / c_lo) / (1 - c_hi / (1 + c_hi) - delta) < 5
    assert 6 * c_hi + 9 * delta < 3
    assert F(5, 8) * (c_lo - F(2, 5) - 5 * delta) > F(29, 1000)
    assert F(15) / F(29, 1000) < 520
    assert F(4, 5) * 520 + 5 == 421
    assert 2 * 520 + 6 * 421 < 3600
    assert 9 * (c_hi + 3 * delta)**2 < 3
    assert (5400 + 3) * delta < F(1, 1000)

    cases = (
        (
            lambda c, phi: ((3 * c - 1) / 2, (3 - 5 * c) / 4, phi),
            F(13, 1000),
            (0, 3),
            "122 243 224 312 331 002 200 000 020 433",
        ),
        (
            lambda c, phi: ((1 - c) / 2, (1 - c) / 4, 1 - phi),
            F(55, 1000),
            (1, 4),
            "010 102 221 022 214 140 430 233 301 403",
        ),
    )

    pair_checks = 0
    for parameters, endpoint, stable_pair, data in cases:
        words = triples(data)
        pair_checks += independent(words, pentagon_edge, 5)

        def weights(c, phi, t):
            b, d, slope = parameters(c, phi)
            return (c / 2 + t, b, c / 2 - t, d + slope * t, d - slope * t)

        assert not pentagon_edge(*stable_pair)
        assert all(
            sum(weights(c, phi, endpoint)[i] for i in stable_pair) - c > 3603 * delta
            for c, phi in corners
        )
        lower = [
            tuple(min(weights(c, phi, t)[i] for c, phi in corners) for i in range(5))
            for t in (0, endpoint)
        ]
        assert min(map(min, lower)) > 0
        for degree in range(4):
            coefficient = sum(
                prod(lower[int(i in positions)][x] for i, x in enumerate(word))
                for word in words
                for positions in combinations(range(3), degree)
            ) / comb(3, degree)
            assert coefficient > c_hi**3 + F(1, 1000)

    print(f"Pentagon cubes: {pair_checks} independent pairs and 8 coefficient bounds")


def verify_graph_maps_and_coloring():
    # The vertices 5 and 6 are the extras x and y in the seven-vertex census.
    graphs = (
        (9, (0, 1, 4), (1, 2, 3), (5, 0, 5, 2, 3, 4, 1), (0, 2)),
        (10, (0, 2, 3, 4), (1, 2, 3), (0, 1, 5, 3, 5, 4, 2), (2, 4)),
        (12, (0, 2, 3, 4), (1, 3, 4), (0, 1, 5, 3, 5, 4, 2), (2, 4)),
        (14, (0, 2, 3, 4), (0, 1, 3, 4), (5, 0, 1, 5, 3, 2, 4), (0, 3)),
    )

    def wheel_edge(a, b):
        return a != b and (5 in (a, b) or pentagon_edge(a, b))

    map_checks = 0
    for label, x_neighbors, y_neighbors, second_map, stable_pair in graphs:
        edges = {
            *(frozenset((a, (a + 1) % 5)) for a in range(5)),
            *(frozenset((5, a)) for a in x_neighbors),
            *(frozenset((6, a)) for a in y_neighbors),
        }
        assert tuple(i for i, image in enumerate(second_map) if image == 5) == stable_pair
        assert not pentagon_edge(*stable_pair)
        for mapping in ((0, 1, 2, 3, 4, 5, 5), second_map):
            for a, b in edges:
                assert wheel_edge(mapping[a], mapping[b])
                map_checks += 1
        if label == 12:
            q12_edges = edges

    # Each orbit of the third strong power is determined by the counts of
    # letters in the three one-coordinate orbits. The two maps below generate
    # a group transitive on both three-letter orbits and fixing vertex 1.
    generators = ((0, 1, 6, 3, 5, 4, 2), (2, 1, 0, 4, 3, 5, 6))
    for mapping in generators:
        assert sorted(mapping) == list(range(7))
        assert {frozenset(mapping[i] for i in e) for e in q12_edges} == q12_edges
    letter_orbit = (0, 1, 0, 3, 3, 3, 0)
    for letter in range(7):
        reached = {letter}
        while True:
            next_reached = reached | {mapping[x] for mapping in generators for x in reached}
            if next_reached == reached:
                break
            reached = next_reached
        assert reached == {i for i, key in enumerate(letter_orbit) if key == letter_orbit[letter]}

    def orbit(word):
        return tuple(sorted(letter_orbit[x] for x in word))

    population = Counter(orbit(word) for word in product(range(7), repeat=3))
    certificate = (
        (74, "111 163 204 400 413 534 552 561 630 653"),
        (846, "021 046 123 220 245 261 356 455 460 513 663"),
        (250, "104 121 234 426 444 515 552 561 625 642"),
        (117, "022 054 064 142 213 300 335 356 402 561 666"),
        (495, "123 161 220 245 455 460 501 513 536 651 663"),
        (90, "042 342 522 554 564 622 654 664"),
        (126, "114 136 162 255 424 443 512 551 560 622 640"),
        (180, "043 100 113 131 235 303 336 425 440 511"),
        (207, "054 165 225 256 266 340 415 421 466 542 653"),
    )
    coverage = Counter()
    pair_checks = 0
    for numerator, data in certificate:
        words = triples(data)
        pair_checks += independent(words, lambda a, b: frozenset((a, b)) in q12_edges, 7)
        for word in words:
            coverage[orbit(word)] += numerator

    assert len(population) == 10
    assert all(coverage[key] >= 74 * size for key, size in population.items())
    weight = F(sum(numerator for numerator, _ in certificate), 74)
    assert weight == F(2385, 74) < F(31824, 10000)**3
    wheel_lower = F(3236, 1000)
    assert (wheel_lower - 1)**2 < 5
    assert (wheel_lower**3 / weight)**125 > 2**9
    print(f"Wheel maps: {map_checks} edge checks")
    print(f"Q12 cube: {pair_checks} independent pairs, {len(population)} orbit constraints")
    print(f"Q12 fractional coloring weight: {weight}")


if __name__ == "__main__":
    verify_pentagon_cubes()
    verify_graph_maps_and_coloring()
