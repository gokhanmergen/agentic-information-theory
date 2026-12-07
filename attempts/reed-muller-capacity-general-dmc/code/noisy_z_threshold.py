"""Exact scalar certificate for the noisy Z-channel rate bound."""

from fractions import Fraction as F


def log_bounds(x, terms=100):
    """Enclose log(x) for x >= 1 using the atanh series."""
    t = (x - 1) / (x + 1)
    term = 2 * t
    lower = F(0)
    for k in range(terms):
        lower += term / (2 * k + 1)
        term *= t * t
    return lower, lower + term / ((2 * terms + 1) * (1 - t * t))


def even_series(x, terms):
    """Lower bound for g(x)/x^2, with the continuous value at zero."""
    power = F(1)
    total = F(0)
    for k in range(1, terms + 1):
        total += power / ((2 * k) * (2 * k - 1))
        power *= x * x
    return total


def psi_series_upper(r, x, terms):
    """Upper bound for psi(-r*x)/x^2, with its value at zero."""
    power = r * r
    total = F(0)
    for k in range(2, terms + 1):
        total += power / (k * (k - 1))
        power *= r * x
    return total + power / ((terms + 1) * terms * (1 - r * x))


def main():
    a = F(22, 25)
    theta = F(17, 20)
    b = F(619, 10_000)
    q_max = F(1, 1000)
    rate = F(4554, 10_000)
    leading_contraction = F(455, 1000)
    _, log_two_upper = log_bounds(F(2))
    _, log_odds_upper = log_bounds((1 + a) / (1 - a))
    assert b * a * log_odds_upper < 1 - theta

    report_mass = b + theta / 2
    report_bias = (b * a + theta / 2) / report_mass
    assert report_mass * report_bias**2 * even_series(report_bias, 200) > (
        rate * log_two_upper
    )

    mean_plus_mass = b * (1 + a) / 2 + theta / 2
    r = theta / (2 * mean_plus_mass)
    cells = 1024
    for i in range(cells):
        left, right = F(i, cells), F(i + 1, cells)
        upper = mean_plus_mass * psi_series_upper(r, right, 64)
        lower = even_series(left, 64)
        assert upper < leading_contraction * lower, i

    erasure_correction = q_max * theta**2 / (4 * (1 - q_max * (b + theta)))
    assert leading_contraction + erasure_correction < rate
    # ln(2) > 2/3 from the first term of the atanh series.
    information_over_q = F(1, 2) + q_max / (
        4 * F(2, 3) * (1 - q_max) * (2 - q_max)
    )
    assert F(91, 100) * information_over_q < rate
    print(f"Passed {cells} exact interval comparisons and 4 exact scalar checks.")


if __name__ == "__main__":
    main()
