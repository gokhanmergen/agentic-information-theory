"""Exact clique and polytope certificate for the pentagon OR cube's fibre bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


# A vertex (x, y, z) has label x + 5*y + 25*z.
CLIQUE_WITNESSES = {
    (1, 0, 0): [(0, 66, 21, 70, 35, 80, 115, 31, 76, 111)],
    (1, 1, 0): [
        (0, 64, 59, 5, 42, 47, 76, 113, 96, 118),
        (0, 69, 74, 23, 42, 76, 110, 97, 46, 118),
    ],
    (1, 1, 1): [
        (0, 61, 66, 5, 38, 99, 102, 94, 33, 122),
        (0, 91, 23, 99, 103, 114, 42, 57, 45, 106),
    ],
    (1, 2, 0): [(0, 86, 111, 83, 94, 97, 108, 119, 122, 100)],
    (1, 1, 2): [(0, 64, 9, 55, 40, 95, 110, 49, 79, 119)],
}
HISTOGRAMS = {
    (1, 0, 0): [(5, 5, 0, 0, 0)],
    (1, 1, 0): [(5, 5, 0, 0, 0), (3, 3, 3, 1, 0)],
    (1, 1, 1): [(5, 5, 0, 0, 0), (4, 3, 3, 0, 0)],
    (1, 2, 0): [(10, 0, 0, 0, 0)],
    (1, 1, 2): [(10, 0, 0, 0, 0)],
}
EXPECTED = {
    (1, 0, 0): (3, 24),
    (1, 1, 0): (6, 14),
    (1, 1, 1): (4, 8),
    (1, 2, 0): (6, 4),
    (1, 1, 2): (12, 4),
}


def digits(label):
    return (label % 5, label // 5 % 5, label // 25)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def verify_clique(frequency, labels):
    vertices = tuple(map(digits, labels))
    assert len(set(vertices)) == 10
    assert all(0 <= label < 125 for label in labels)
    for left, right in combinations(vertices, 2):
        assert any((a - b) % 5 in (1, 4) for a, b in zip(left, right))
    counts = Counter(dot(frequency, vertex) % 5 for vertex in vertices)
    return tuple(counts[i] for i in range(5))


def projective_line(vector):
    first = next(value for value in vector if value)
    scale = pow(first, -1, 5)
    return tuple(scale * value % 5 for value in vector)


def frequency_orbit(vector):
    return {
        projective_line(tuple(sign * coordinate % 5 for sign, coordinate in zip(signs, order)))
        for order in set(permutations(vector))
        for signs in product((1, -1), repeat=3)
    }


def solve_vertex(active_rows):
    # Equalities are sum(z) = -1 and active_row . z = 0.
    matrix = [
        [*(Fraction(value) for value in row), Fraction(rhs)]
        for row, rhs in zip(((1,) * 5, *active_rows), (-1, 0, 0, 0, 0))
    ]
    for column in range(5):
        pivot = next((i for i in range(column, 5) if matrix[i][column]), None)
        if pivot is None:
            return None
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        scale = matrix[column][column]
        matrix[column] = [value / scale for value in matrix[column]]
        for i in range(5):
            if i != column and matrix[i][column]:
                scale = matrix[i][column]
                matrix[i] = [a - scale * b for a, b in zip(matrix[i], matrix[column])]
    return tuple(row[-1] for row in matrix)


def maximum_line_energy(histograms):
    rows = sorted({
        row[shift:] + row[:shift]
        for histogram in histograms
        for row in (histogram, histogram[::-1])
        for shift in range(5)
    })
    vertices = set()
    for active in combinations(rows, 4):
        vertex = solve_vertex(active)
        if vertex is not None and all(dot(row, vertex) <= 0 for row in rows):
            vertices.add(vertex)
    return max(5 * dot(vertex, vertex) - 1 for vertex in vertices), len(vertices)


def upper_bound(clique_cap):
    def permitted(size):
        residue = size % 125
        twice_deficit = 25 * clique_cap - 2 * size
        return 4 * residue * (125 - residue) <= 260 * twice_deficit ** 2

    return next(size for size in range(25 * clique_cap // 2, -1, -1) if permitted(size))


def main():
    distinct_lines = set()
    total = 0
    for frequency, cliques in CLIQUE_WITNESSES.items():
        histograms = [verify_clique(frequency, clique) for clique in cliques]
        assert histograms == HISTOGRAMS[frequency]
        orbit = frequency_orbit(frequency)
        assert distinct_lines.isdisjoint(orbit)
        distinct_lines.update(orbit)
        maximum, vertices = maximum_line_energy(histograms)
        assert (len(orbit), maximum) == EXPECTED[frequency]
        total += len(orbit) * maximum
        print(f"{frequency}: {len(orbit)} lines, {vertices} vertices, maximum {maximum}")

    assert len(distinct_lines) == (5 ** 3 - 1) // 4
    assert total == 260
    bounds = [upper_bound(cap) for cap in range(10)]
    assert bounds == [0, 10, 22, 34, 46, 58, 71, 83, 96, 109]
    assert upper_bound(8) == 96
    assert upper_bound(96) == 1196
    print(f"Fourier energy coefficient {total}; upper bounds {upper_bound(8)}, {upper_bound(96)}")


if __name__ == "__main__":
    main()
