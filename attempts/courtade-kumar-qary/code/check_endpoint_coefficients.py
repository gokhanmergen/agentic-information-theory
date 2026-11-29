"""Check the endpoint coefficients and equality cases using exact fractions."""

from fractions import Fraction
from itertools import product


def is_dictator(words, labels, q):
    for axis in range(len(words[0])):
        fibers = [{label for x, label in zip(words, labels) if x[axis] == value}
                  for value in range(q)]
        if all(len(fiber) == 1 for fiber in fibers) and len(set(labels)) == q:
            return True
    return False


def coefficient_and_residual(words, labels, q, n):
    size = len(words)
    coefficient = Fraction(0)
    residual = Fraction(0)
    for label in range(q):
        fiber = [x for x, a in zip(words, labels) if a == label]
        count = len(fiber)
        if not count:
            continue
        counts = [[sum(x[i] == v for x in fiber) for v in range(q)]
                  for i in range(n)]
        # Multiplying the centered conditional means and residuals by size
        # makes them integers. Dividing by size² * count yields the terms in
        # the coefficient and in its missing variance respectively.
        first = [sum(q * counts[i][x[i]] - count for i in range(n))
                 for x in words]
        error = [size * (a == label) - count - value
                 for a, value in zip(labels, first)]
        coefficient += Fraction(sum(value**2 for value in first), size**2 * count)
        residual += Fraction(sum(value**2 for value in error), size**2 * count)
    return coefficient, residual


def directed_boundary_edges(words, q):
    indices = {x: index for index, x in enumerate(words)}
    for index, x in enumerate(words):
        for axis, value in enumerate(x):
            for alternative in range(q):
                if alternative != value:
                    y = x[:axis] + (alternative,) + x[axis + 1:]
                    yield index, indices[y]


def check(q, n):
    words = tuple(product(range(q), repeat=n))
    size = len(words)
    smallest_gap = None
    maximizers = 0
    minimum_boundary_gap = None
    edges = tuple(directed_boundary_edges(words, q))
    for labels in product(range(q), repeat=size):
        coefficient, residual = coefficient_and_residual(words, labels, q, n)
        assert coefficient + residual == len(set(labels)) - 1
        gap = (q - 1) - coefficient
        assert gap >= 0
        assert (gap == 0) == is_dictator(words, labels, q)
        if gap == 0:
            maximizers += 1
        else:
            assert gap >= Fraction(1, 4 * size)
            smallest_gap = gap if smallest_gap is None else min(smallest_gap, gap)
        if all(labels.count(a) == size // q for a in range(q)):
            boundary = sum(labels[x] != labels[y] for x, y in edges)
            boundary_gap = Fraction(boundary, size * (q - 1)) - 1
            assert (boundary_gap == 0) == (gap == 0)
            if gap > 0:
                assert boundary_gap >= Fraction(1, 4 * size)
                minimum_boundary_gap = (boundary_gap if minimum_boundary_gap is None
                                        else min(minimum_boundary_gap, boundary_gap))
    print(f"q={q} n={n}: {q**size:,} functions, {maximizers} dictators,"
          f" minimum positive quadratic gap {smallest_gap},"
          f" minimum positive balanced boundary gap {minimum_boundary_gap}")


if __name__ == "__main__":
    check(q=2, n=3)
    check(q=3, n=2)

