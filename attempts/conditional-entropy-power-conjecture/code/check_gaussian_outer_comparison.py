#!/usr/bin/env python3
"""Exact finite checks for the anisotropic Gaussian outer-summand proof."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def determinant(covariance):
    first, second, cross = covariance
    return first * second - cross**2


def add_covariances(*covariances):
    return tuple(map(sum, zip(*covariances)))


def check_comparator():
    comparator_checks = 0
    mode_checks = 0
    scales = (Q(1, 7), Q(1), Q(11, 2))
    ratios = (Q(1, 13), Q(1, 3), Q(1), Q(2), Q(17))
    for kappa in scales:
        weight = 1 / (1 + kappa)
        for offsets in product(ratios, repeat=3):
            common = scales
            left = tuple(c * (kappa + offset) for c, offset in zip(common, offsets))
            right = tuple(
                kappa * c * (a + c) / (a - kappa * c)
                for a, c in zip(left, common)
            )
            triple = tuple(a + b + c for a, b, c in zip(left, right, common))
            assert all(
                a * b == kappa * c * s
                for a, b, c, s in zip(left, right, common, triple)
            )
            assert prod((a + c) * (b + c) for a, b, c in zip(left, right, common)) == (
                (1 + kappa) ** 3 * prod(common) * prod(triple)
            )
            p = tuple(c / (c + a) for a, c in zip(left, common))
            q = tuple(c / (c + b) for b, c in zip(right, common))
            r = tuple(c / s for c, s in zip(common, triple))
            for pi, qi, ri in zip(p, q, r):
                assert ri < pi / weight < 1 and ri < qi / weight < 1
                assert pi + qi == weight * (1 + ri)
            comparator_checks += 1

            for degrees in product(range(4), repeat=3):
                degree = sum(degrees)
                if degree == 0:
                    continue
                p_mode, q_mode, r_mode = (
                    prod(value**power for value, power in zip(retention, degrees))
                    for retention in (p, q, r)
                )
                defect = weight * (1 + r_mode) - p_mode - q_mode
                assert defect == 0 if degree == 1 else defect > 0
                mode_checks += 1
    return comparator_checks, mode_checks


def check_gaussian_hessian():
    # If M = Cov(U) - I, det Cov(output) = det(I + diag(p, q) M).
    # The affine trace term of D does not contribute to its Hessian.
    count = 0
    for variance1, variance2, cross in product(
        (Q(1, 4), Q(1), Q(5, 2)), (Q(1, 3), Q(1), Q(7)), (Q(-1, 3), Q(0), Q(2, 3))
    ):
        if determinant((variance1, variance2, cross)) <= 0:
            continue
        first, second = variance1 - 1, variance2 - 1
        delta = first * second - cross**2
        for p, q in product((Q(1, 9), Q(1, 2), Q(8, 9)), repeat=2):
            det = 1 + p * first + q * second + p * q * delta
            derivatives = (first + q * delta, second + p * delta)
            assert det > 0

            # Rescale I - Cov(output)^(-1) to remove the factors sqrt(p_i p_j)
            # in the log-density Hessian. The rescaled entries are rational.
            rescaled_score_hessian = (
                ((1 - (1 + q * second) / det) / p, cross / det),
                (cross / det, (1 - (1 + p * first) / det) / q),
            )
            for i, j in product(range(2), repeat=2):
                mixed = delta if i != j else 0
                twice_kl_hessian = (derivatives[i] * derivatives[j] - det * mixed) / det**2
                assert twice_kl_hessian == rescaled_score_hessian[i][j] ** 2
                count += 1
    return count


def check_bivariate_gap():
    values = (Q(1, 2), Q(1), Q(2))
    count = equalities = 0
    for a1, a2, b1, b2, c1, c2 in product(values, repeat=6):
        left, right = (a1, a2, 0), (b1, b2, 0)
        for cross in (Q(-1, 2), Q(0), Q(1, 4)):
            common = (c1, c2, cross)
            if determinant(common) <= 0:
                continue
            triple = add_covariances(left, right, common)
            left_squared = determinant(add_covariances(left, common)) * determinant(
                add_covariances(right, common)
            )
            shared_squared = determinant(common) * determinant(triple)
            outer_squared = determinant(left) * determinant(right)
            residual = left_squared - shared_squared - outer_squared
            assert residual >= 0 and residual**2 >= 4 * shared_squared * outer_squared
            equality = residual**2 == 4 * shared_squared * outer_squared

            # Check A adj(C) B is a positive multiple of A + B + C.
            multiplier = a1 * b1 * c2 / triple[0]
            proportional = (
                a2 * b2 * c1 == multiplier * triple[1]
                and -a1 * b2 * cross == multiplier * cross
                and -a2 * b1 * cross == multiplier * cross
            )
            assert equality == proportional
            equalities += equality
            count += 1
    assert equalities > 0
    return count, equalities


if __name__ == "__main__":
    comparators, modes = check_comparator()
    hessian_entries = check_gaussian_hessian()
    gaussian_gaps, gaussian_equalities = check_bivariate_gap()
    print(f"Passed {comparators} comparator identities and {modes} polynomial-mode checks.")
    print(f"Passed {hessian_entries} correlated Gaussian Hessian entry checks.")
    print(f"Passed {gaussian_gaps} bivariate Gaussian gap checks, including {gaussian_equalities} equalities.")
