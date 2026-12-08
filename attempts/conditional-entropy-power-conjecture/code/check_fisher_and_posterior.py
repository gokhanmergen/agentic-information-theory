"""Exact finite checks for the anisotropic Fisher and posterior expansions."""

from fractions import Fraction
from itertools import product


def mat_add(left, right, sign=1):
    return tuple(
        tuple(x + sign * y for x, y in zip(row_left, row_right))
        for row_left, row_right in zip(left, right)
    )


def determinant(matrix):
    (a, b), (c, d) = matrix
    return a * d - b * c


def inverse(matrix):
    (a, b), (c, d) = matrix
    det = determinant(matrix)
    return (
        (Fraction(d, det), Fraction(-b, det)),
        (Fraction(-c, det), Fraction(a, det)),
    )


def matmul(left, right):
    return tuple(
        tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*right))
        for row in left
    )


def check_fisher_identity():
    matrices = [
        ((a, b), (b, c))
        for a, b, c in product(range(1, 5), range(-2, 3), range(1, 5))
        if a * c > b * b
    ]
    count = 0
    for covariance, noise in product(matrices, repeat=2):
        if matmul(covariance, noise) == matmul(noise, covariance):
            continue
        initial = inverse(covariance)
        final = inverse(mat_add(covariance, noise))
        loss = mat_add(initial, final, -1)
        assert loss == matmul(matmul(initial, noise), final)
        assert determinant(loss) == (
            determinant(initial) * determinant(noise) * determinant(final)
        )
        count += 1
    return count


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def bilinear(left, matrix, right):
    return sum(x * dot(row, right) for x, row in zip(left, matrix))


def quadratic_product(left, right):
    """Product coefficients through degree two."""
    return tuple(sum(left[j] * right[k - j] for j in range(k + 1)) for k in range(3))


def polynomial_mean(polynomials):
    return tuple(Fraction(sum(column), len(column)) for column in zip(*polynomials))


def centered_law(first, second):
    return (first, second, tuple(-x - y for x, y in zip(first, second)))


def check_posterior_coefficient():
    seeds = [(1, 0), (0, 1), (2, -1), (-1, -2)]
    laws = [centered_law(x, y) for x, y in product(seeds, repeat=2)]
    scores = [(1, 2), (0, 0), (Fraction(1, 2), -1)]
    hessians = [((-1, 0), (0, -1)), ((2, -1), (-1, 3))]
    count = 0
    for xs, ys, score, normalized_hessian in product(laws, laws, scores, hessians):
        likelihoods = {}
        for i, j in product(range(len(xs)), range(len(ys))):
            vector_sum = tuple(x + y for x, y in zip(xs[i], ys[j]))
            likelihoods[i, j] = (
                1,
                -dot(score, vector_sum),
                Fraction(bilinear(vector_sum, normalized_hessian, vector_sum), 2),
            )
        marginal_x = [
            polynomial_mean([likelihoods[i, j] for j in range(len(ys))])
            for i in range(len(xs))
        ]
        marginal_y = [
            polynomial_mean([likelihoods[i, j] for i in range(len(xs))])
            for j in range(len(ys))
        ]
        total = polynomial_mean(list(likelihoods.values()))
        for (i, j), likelihood in likelihoods.items():
            joint = quadratic_product(likelihood, total)
            marginals = quadratic_product(marginal_x[i], marginal_y[j])
            interaction = bilinear(xs[i], normalized_hessian, ys[j])
            interaction -= dot(xs[i], score) * dot(ys[j], score)
            assert tuple(x - y for x, y in zip(joint, marginals)) == (0, 0, interaction)
            count += 1
    return count


if __name__ == "__main__":
    print(f"{check_fisher_identity()} noncommuting matrix pairs")
    print(f"{check_posterior_coefficient()} exact posterior coefficient comparisons")
