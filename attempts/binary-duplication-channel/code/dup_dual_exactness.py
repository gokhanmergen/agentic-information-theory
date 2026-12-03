"""Certify the geometric sticky channel's dual attainability cutoff."""

from fractions import Fraction
from math import comb

from flint import arb, ctx


def ball(value):
    return arb(value.numerator) / value.denominator


def log_rational(value):
    return ball(value).log()


def log_mean_defect(y):
    if y == 0:
        return arb(1) / 2
    if y == 1:
        return arb(1)
    return 1 / ball(y) + 1 / log_rational(1 - y)


def lower_branch_density(p, x):
    u = -log_rational(x)
    difference = log_rational((1 - p * x) / (1 - p))
    return difference / (u * (u + difference))


def bound_integrals(p_lower, p_upper, cells):
    """Upper bound log(J) and L_0 over a closed parameter interval."""
    width = 1 / ((1 + p_lower) * cells)
    # Below x=1/(1+p), A is increasing in x and p.
    assert lower_branch_density(p_upper, width) < arb(1) / 2
    log_j = (1 + log_rational(1 - p_upper) / log_rational(width)).log()
    excess = arb(0)
    for index in range(1, cells):
        x_left, x_right = index * width, (index + 1) * width
        a_upper = lower_branch_density(p_upper, x_right)
        a_excess = a_upper - arb(1) / 2
        log_j += a_upper * log_rational(x_right / x_left)
        excess += (a_excess + abs(a_excess)) / 2 * log_rational(
            (1 - x_left) / (1 - x_right)
        )

    # Above x=1/(1+p) use z=(1-x)/(px). On the first cell A-1/2 <= z.
    width = Fraction(1, cells)
    log_j += ball(p_upper * width * (Fraction(1, 2) + width))
    excess += ball(width)
    for index in range(1, cells):
        z_left, z_right = index * width, (index + 1) * width
        y_d_upper = p_upper * z_right / (1 - p_upper + p_upper * z_right)
        y_lower = p_lower * z_left / (1 + p_lower * z_left)
        a_upper = (
            log_mean_defect(y_d_upper)
            + log_mean_defect(z_right)
            - log_mean_defect(y_lower)
        )
        denominator = 1 + p_lower * z_left
        log_j += a_upper * ball(p_upper * width / denominator)
        excess += (a_upper - arb(1) / 2) * log_rational(z_right / z_left) / ball(
            denominator
        )
    return log_j, excess


def g_coefficients(output_max, degree):
    logs = [arb(s).log() for s in range(1, output_max + degree + 1)]
    # At order k=2 the differences are J_{2,s}. Larger k use
    # J_{k+1,s}=J_{k,s}-J_{k,s+1}.
    differences = [right - left for left, right in zip(logs, logs[1:])]
    coefficients = [[arb(0), s * logs[s - 1]] for s in range(1, output_max + 1)]
    for k in range(2, degree + 1):
        sign = (-1) ** (k + 1)
        for s, row in enumerate(coefficients, 1):
            row.append(comb(s + k - 1, k) * (sign * differences[0] - differences[s - 1]))
        differences = [left - right for left, right in zip(differences, differences[1:])]
    return coefficients


def g_value(coefficients, p, p_upper, s):
    value = arb(0)
    for coefficient in reversed(coefficients):
        value = p * value + coefficient
    first_omitted = len(coefficients)
    ratio = p_upper * Fraction(s + first_omitted, first_omitted + 1)
    assert ratio < 1
    tail = 2 * comb(s + first_omitted - 1, first_omitted) * p_upper**first_omitted
    tail /= 1 - ratio
    return value + arb(0, ball(tail).upper())


def entropy(p):
    q = 1 - p
    return -p * p.log() - q * q.log()


def verify_odd_moments():
    coefficients = g_coefficients(4, 64)
    subdivisions = 1024
    for index in range(subdivisions // 4, subdivisions // 2):
        p_upper = Fraction(index + 1, subdivisions)
        midpoint = Fraction(2 * index + 1, 2 * subdivisions)
        radius = Fraction(1, 2 * subdivisions)
        p = arb(ball(midpoint), ball(radius))
        h = entropy(p)
        g1, g2, g3, g4 = [
            g_value(row, p, p_upper, s) for s, row in enumerate(coefficients, 1)
        ]
        m1 = (g2 - g1 - h).exp()
        m2 = (g3 - g1 - 2 * h).exp()
        m3 = (g4 - g1 - 3 * h).exp()
        cubic = m3 - 3 * m2 / 2 + 3 * m1 / 4 - arb(1) / 8
        assert cubic > arb(9) / 500

    for index in range(16, 32):
        left, right = Fraction(index, 64), Fraction(index + 1, 64)
        log_j, excess = bound_integrals(left, right, 256)
        assert log_j < arb(3).log()
        assert excess < arb(7) / 25

    positive = arb(5).sqrt() * (-arb(39) / 50).exp() / 2
    negative = (-arb(4) / 5).exp() + 5 * (arb(3) / 4) ** 20
    assert positive > negative


def verify_threshold():
    output_max = 80
    coefficients = g_coefficients(output_max, 320)

    def bounds(p_exact):
        p = ball(p_exact)
        h = entropy(p)
        head = arb(0)
        for s, row in enumerate(coefficients, 1):
            head += (g_value(row, p, p_exact, s) - h * s).exp() * (2 * p) ** s
        tail = (2 * p) ** (output_max + 1) / (1 - 2 * p)
        return head, head + tail

    _, upper = bounds(Fraction(421, 1000))
    lower, _ = bounds(Fraction(211, 500))
    assert upper < 1 < lower


if __name__ == "__main__":
    ctx.prec = 512
    verify_odd_moments()
    verify_threshold()
    print("Verified the odd moments and 421/1000 < p_* < 211/500.")
