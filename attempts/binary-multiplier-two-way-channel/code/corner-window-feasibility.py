"""Verify the approximate symmetric support's two-use tangencies exactly."""

from fractions import Fraction as Q


LARGE, SMALL, CENTRAL = map(Q, ("0.96851812", "0.39816344", "0.71026383"))
TANGENT = Q("0.66353023")
SUPPORT = [(LARGE, SMALL), (CENTRAL, CENTRAL), (SMALL, LARGE)]
TYPES = [(0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 2, 0),
         (1, 2, 1), (2, 0, 1), (2, 1, 2)]


def constraint_column(first, zero_branch, one_branch):
    a, b = SUPPORT[first]
    a_zero, b_zero = SUPPORT[zero_branch]
    a_one, b_one = SUPPORT[one_branch]
    q00 = (1 - a) * (1 - b)
    q01 = (1 - a) * b
    q10 = a * (1 - b)
    active = (q01 + q10) / (1 - a * b)
    x0, y0 = a_one, b_zero
    x1 = (a_zero - (1 - active) * x0) / active
    y1 = (b_one - (1 - active) * y0) / active
    assert all(0 <= value <= 1 for value in (x0, x1, y0, y1))
    v = TANGENT
    return [
        Q(1),
        b * (a - v),
        a * (b - v),
        q01 * y1 * (x0 - v),
        q10 * x1 * (y0 - v),
        q00 * y0 * (x0 - v) + q10 * y0 * (x1 - v),
        q00 * x0 * (y0 - v) + q01 * x0 * (y1 - v),
    ]


def solve(columns, target):
    rows = [list(row) + [rhs] for row, rhs in zip(zip(*columns), target)]
    size = len(target)
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j] != 0)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        divisor = rows[j][j]
        rows[j] = [value / divisor for value in rows[j]]
        for i in range(size):
            if i != j:
                multiplier = rows[i][j]
                rows[i] = [v - multiplier * p for v, p in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def main():
    columns = [constraint_column(*indices) for indices in TYPES]
    target = [Q(1)] + [Q(0)] * 6
    weights = solve(columns, target)
    assert all(weight > 0 for weight in weights)
    assert [sum(w * a for w, a in zip(weights, row))
            for row in zip(*columns)] == target
    for indices, weight in zip(TYPES, weights):
        print(indices, f"{float(weight):.10f}")


if __name__ == "__main__":
    main()
