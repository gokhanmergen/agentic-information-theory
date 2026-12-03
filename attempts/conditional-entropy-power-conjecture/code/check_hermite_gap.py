"""Check the local strong EPI matrix identities with exact rational arithmetic."""

from fractions import Fraction
from itertools import combinations, product


def diagonal(values):
    return [[value if i == j else 0 for j in range(3)] for i, value in enumerate(values)]


def outer(vector):
    return [[left * right for right in vector] for left in vector]


def add(matrix, other, scale=1):
    return [
        [left + scale * right for left, right in zip(row, other_row)]
        for row, other_row in zip(matrix, other)
    ]


def determinant(matrix, indices):
    if len(indices) == 1:
        i, = indices
        return matrix[i][i]
    if len(indices) == 2:
        i, j = indices
        return matrix[i][i] * matrix[j][j] - matrix[i][j] * matrix[j][i]
    first, second, third = matrix
    return (
        first[0] * (second[1] * third[2] - second[2] * third[1])
        - first[1] * (second[0] * third[2] - second[2] * third[0])
        + first[2] * (second[0] * third[1] - second[1] * third[0])
    )


def rescaled_form(k, variances, weights, larger, smaller, total):
    _, _, s = weights
    form = diagonal([weight * (larger / var)**k for var, weight in zip(variances, weights)])
    form = add(form, outer((1, 1, 1)), s * (larger / total)**k)
    form = add(form, outer((1, 0, 1)), -1)
    return add(form, outer((0, 1, 1)), -(larger / smaller)**k)


def check(a, b, c):
    variances = (a, b, c)
    larger, smaller, total = a + c, b + c, a + b + c
    r = a * b / (larger * smaller)
    s = c * total / (larger * smaller)
    assert r + s == 1
    weights = (r, r, s)
    expected = outer((1 - a / total, 1 - b / total, -1 - c / total))
    actual = rescaled_form(2, variances, weights, larger, smaller, total)
    for i, j in product(range(3), repeat=2):
        assert actual[i][j] * variances[i] * variances[j] / larger**2 == r * s * expected[i][j]

    theta = (a / total, b / smaller, c / smaller)
    bound = [
        weight * (1 - var / larger) * (1 - parameter)
        for var, weight, parameter in zip(variances, weights, theta)
    ]
    assert min(bound) > 0
    previous = actual
    for k in range(3, 17):
        current = rescaled_form(k, variances, weights, larger, smaller, total)
        increment = add(current, previous, -1)
        scaled_bound = [m * (larger / var)**k for m, var in zip(bound, variances)]
        residual = add(increment, diagonal(scaled_bound), -1)
        for size in range(1, 4):
            for indices in combinations(range(3), size):
                assert determinant(residual, indices) >= 0, (a, b, c, k, indices)
        previous = current


def main():
    cases = 0
    for a in range(1, 13):
        for b in range(1, a + 1):
            for c in range(1, 13):
                check(*map(Fraction, (a, b, c)))
                cases += 1
    print(f"Verified {cases} variance triples and {cases * 14} Hermite increments.")


if __name__ == "__main__":
    main()
