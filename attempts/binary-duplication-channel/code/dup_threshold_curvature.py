"""Certify positive curvature of the zero-intercept dual at its threshold."""

from fractions import Fraction
from math import comb, prod

from flint import arb, ctx

from dup_dual_exactness import ball, entropy, g_coefficients


def g_derivative(row, p, p_upper, s, order):
    """Evaluate the differentiated series with a geometric tail enclosure."""
    value = arb(0)
    for k in range(len(row) - 1, order - 1, -1):
        value = p * value + prod(range(k - order + 1, k + 1)) * row[k]
    first = len(row)
    ratio = ball(p_upper * Fraction(s + first, first + 1 - order))
    assert ratio < 1
    tail = (
        2 * comb(s + first - 1, first)
        * prod(range(first - order + 1, first + 1))
        * ball(p_upper) ** (first - order) / (1 - ratio)
    )
    return value + arb(0, tail.upper())


def bracket_threshold(coefficients):
    left, right = Fraction(421, 1000), Fraction(422, 1000)
    for _ in range(16):
        midpoint = (left + right) / 2
        p = ball(midpoint)
        h = entropy(p)
        head = sum(
            (g_derivative(row, p, midpoint, s, 0) - s * h).exp() * (2 * p) ** s
            for s, row in enumerate(coefficients, 1)
        )
        tail = (2 * p) ** (len(coefficients) + 1) / (1 - 2 * p)
        if head > 1:
            right = midpoint
        elif head + tail < 1:
            left = midpoint
        else:
            raise ArithmeticError("Threshold bracket is wider than expected")
    return left, right


def output_tail(rho_upper, first):
    """Upper bounds for the tails of sum rho^s * s and sum rho^s * s(s+1)."""
    rho = ball(rho_upper)
    scale = rho**first
    gap = 1 - rho
    return (
        scale * (first / gap + rho / gap**2),
        scale * (
            first * (first + 1) / gap
            + (2 * first + 2) * rho / gap**2
            + 2 * rho**2 / gap**3
        ),
    )


def verify_threshold_curvature(coefficients):
    left, right = bracket_threshold(coefficients)
    midpoint = ball((left + right) / 2)
    radius = ball((right - left) / 2)
    p = arb(midpoint, radius)
    q = 1 - p
    rho = 2 * p  # At the threshold, rho(p) = 2p.
    h = entropy(p)
    h_prime = (q / p).log()
    h_second = -1 / (p * q)

    head = []
    for s, row in enumerate(coefficients, 1):
        derivative_bounds = (
            4 * s * (s + 1), 7 * s * (s + 1), 6 * s * (s + 1) * (s + 2)
        )
        g, g_prime, g_second = (
            g_derivative(row, midpoint, right, s, order)
            + arb(0, (bound * radius).upper())
            for order, bound in enumerate(derivative_bounds)
        )
        mass = (g - s * h).exp() * rho**s
        head.append((s, mass, g_prime, g_second))

    tail_mean, tail_quadratic = output_tail(2 * right, len(head) + 1)
    mean = sum(s * mass for s, mass, _, _ in head) + arb(0, tail_mean.upper())
    # For this p interval, |g'| <= 4 s(s+1), |g''| <= 7 s(s+1).
    z_prime = (
        sum(mass * first for _, mass, first, _ in head)
        + arb(0, (4 * tail_quadratic).upper())
    ) / mean
    z_second_lower = (
        sum(mass * (second + (first - s * z_prime) ** 2)
            for s, mass, first, second in head)
        - 7 * tail_quadratic
    ) / mean
    curvature_lower = (
        (z_second_lower - h_second) / q
        + 2 * (z_prime - h_prime) / q**2
        - 2 * rho.log() / q**3
    )
    assert curvature_lower > 1
    print(f"Threshold bracket: {left} < p_* < {right}")
    print("Certified U''(p_*) > 1 in nats per input bit.")


if __name__ == "__main__":
    ctx.prec = 1024
    verify_threshold_curvature(g_coefficients(output_max=140, degree=512))
