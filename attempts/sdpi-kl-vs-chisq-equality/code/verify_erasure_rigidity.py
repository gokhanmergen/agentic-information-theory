"""Exact arithmetic checks for the SDPI erasure characterization attempt."""

from fractions import Fraction as F
from itertools import combinations


def grid(dimension, denominator):
    """Enumerate the closed rational simplex of the given denominator."""
    for cuts in combinations(range(1, denominator + dimension), dimension - 1):
        endpoints = (0, *cuts, denominator + dimension)
        yield tuple(F(right - left - 1, denominator)
                    for left, right in zip(endpoints, endpoints[1:]))


def vertices(dimension):
    return tuple(tuple(F(i == j) for j in range(dimension))
                 for i in range(dimension))


def posterior_cubic(prior, posterior):
    dimension = len(prior)
    ratios = tuple(r / q for r, q in zip(posterior, prior))
    return sum(posterior[i] * (ratios[j] - ratios[k]) ** 2
               for j, k in combinations(range(dimension), 2)
               for i in range(dimension) if i not in (j, k))


def interpolant(prior, posterior, i):
    other = iter(a for a in range(len(prior)) if a != i)
    j, k = next(other), next(other)
    ratios = tuple(r / q for r, q in zip(posterior, prior))
    return prior[i] ** 2 * (ratios[i] - ratios[j]) * (ratios[i] - ratios[k])


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def check_simplex(prior, denominator):
    dimension = len(prior)
    corners = vertices(dimension)
    for i in range(dimension):
        assert interpolant(prior, prior, i) == 0
        assert all(interpolant(prior, corner, i) == int(i == j)
                   for j, corner in enumerate(corners))

    count = 0
    for posterior in grid(dimension, denominator):
        value = posterior_cubic(prior, posterior)
        assert value >= 0
        assert (value == 0) == (posterior == prior or posterior in corners)
        decomposition = F(0)
        for j, k in combinations(range(dimension), 2):
            d = posterior[j] / prior[j] - posterior[k] / prior[k]
            for i in range(dimension):
                if i not in (j, k):
                    a = posterior[i] - prior[i]
                    decomposition += prior[i] * d ** 2
                    decomposition += ((a + d) ** 3 + (a - d) ** 3 - 2 * a ** 3) / 6
        assert value == decomposition
        count += 1
    return count


def check_channel(prior, strength):
    dimension = len(prior)
    posteriors = tuple(tuple((1 - strength) * q + strength * v
                             for q, v in zip(prior, corner))
                       for corner in vertices(dimension))
    expected_cubic = sum(w * posterior_cubic(prior, r)
                         for w, r in zip(prior, posteriors))
    coefficient = sum((1 - prior[j] - prior[k]) *
                      (1 / prior[j] + 1 / prior[k])
                      for j, k in combinations(range(dimension), 2))
    assert expected_cubic == strength ** 2 * (1 - strength) * coefficient

    # Centered indicator scores span the mean-zero input space.
    for j in range(dimension):
        for k in range(dimension):
            score_j = tuple(F(i == j) - prior[j] for i in range(dimension))
            score_k = tuple(F(i == k) - prior[k] for i in range(dimension))
            expected_product = sum(w * dot(r, score_j) * dot(r, score_k)
                                   for w, r in zip(prior, posteriors))
            base_product = sum(w * u * v
                               for w, u, v in zip(prior, score_j, score_k))
            assert expected_product == strength ** 2 * base_product


def main():
    experiments = (
        ((F(1, 3), F(1, 3), F(1, 3)), 30),
        ((F(1, 6), F(2, 6), F(3, 6)), 30),
        ((F(1, 10), F(2, 10), F(3, 10), F(4, 10)), 20),
        ((F(1, 15), F(2, 15), F(3, 15), F(4, 15), F(5, 15)), 15),
    )
    simplex_count = 0
    channel_count = 0
    for prior, denominator in experiments:
        simplex_count += check_simplex(prior, denominator)
        for numerator in range(21):
            check_channel(prior, F(numerator, 20))
            channel_count += 1

    # The flagged channel has exactly the two cell-contrast directions on top.
    assert F(9, 11) * F(1, 5) < F(2, 11)
    # Monotonicity of log converts the KL witness to an integer comparison.
    assert F(16, 15) ** 9 > F(4, 3) ** 2
    print(f"Verified {simplex_count} rational posteriors, {channel_count} flat channels, "
          "and the two flagged-channel inequalities.")


if __name__ == "__main__":
    main()
