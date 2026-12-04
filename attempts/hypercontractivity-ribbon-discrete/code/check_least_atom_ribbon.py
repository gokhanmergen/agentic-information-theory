"""Exact finite checks for the least-atom hypercontractivity comparison."""

from fractions import Fraction as F
from math import isqrt


def comparison_moment(r, v, u, q):
    return (v * (1 + r * u) ** q + r * (1 - v * u) ** q) / (r + v)


def threshold_polynomials(r, v):
    cubic_slice = v**4 / r + (r + 3) * v**2 - 1
    quartic_slice = v**4 + (r - 1) * v**3 + r * (r + 1) * v**2 - r * (r + 3) * v + r
    return cubic_slice, quartic_slice


def bracket(increasing_polynomial, upper):
    lower = F(0)
    assert increasing_polynomial(lower) < 0 < increasing_polynomial(upper)
    for _ in range(48):
        midpoint = (lower + upper) / 2
        if increasing_polynomial(midpoint) <= 0:
            lower = midpoint
        else:
            upper = midpoint
    return lower, upper


def check_thresholds():
    comparisons = 0
    for r in map(F, (1, F(3, 2), 2, 3, 4, 9, 24, 99, 999)):
        for q in (3, 4):
            sign = 1 if q == 3 else -1
            lower, upper = bracket(
                lambda v: sign * threshold_polynomials(r, v)[q - 3], F(1, q - 1)
            )
            for step in range(101):
                u = F(step, 100)
                output = comparison_moment(r, lower, u, q)
                assert output**2 <= (1 + r * u**2) ** q
                comparisons += 1
            if q == 3:
                u = (1 - upper / r) / (1 + upper)
            else:
                a = 1 - upper * (r - upper + upper**2 / r)
                u = 2 * upper * (1 - upper / r) / a
            assert 0 < u < 1
            assert comparison_moment(r, upper, u, q) ** 2 > (1 + r * u**2) ** q
            comparisons += 1
            if r in (1, 2, 9):
                print(f"r={str(r):>2}, (2,{q}) threshold ≈ {float(lower):.10f}")
    return comparisons


def strict_channel(pi, v, retention, reveal_weight):
    """Return the exact joint law constructed in Claim 2."""
    r = (1 - pi[0]) / pi[0]
    s = (v / retention**2 - reveal_weight) / (1 - reveal_weight)
    assert 0 < s < 1
    signal = s * (1 + r) / (r + s)
    branches = []
    for x in range(len(pi)):
        copy = [reveal_weight * (x == z) for z in range(len(pi))]
        emit = signal if x == 0 else 0
        branches.append(copy + [(1 - reveal_weight) * emit, (1 - reveal_weight) * (1 - emit)])
    marginal = [sum(p * entry for p, entry in zip(pi, column)) for column in zip(*branches)]
    return [
        [p * (retention * entry + (1 - retention) * py) for entry, py in zip(row, marginal)]
        for p, row in zip(pi, branches)
    ]


def sqrt_bound(value, upper):
    """Dyadic bounds on a rational square root, using integer arithmetic."""
    scale = 2**80
    radicand = value.numerator * scale**2 // value.denominator
    return F(isqrt(radicand) + upper, scale)


def check_channels():
    comparisons = 0
    # In each input law the marked group has probability 1/2, and the
    # least-atom ratio is a square. Its +/- 1 test has exact variance one.
    for pi, group, root_r in (
        ([F(1, 5), F(3, 10), F(1, 2)], {0, 1}, 2),
        ([F(1, 10)] * 10, set(range(5)), 3),
    ):
        r = F(root_r**2)
        for v in map(F, (F(1, 20), F(1, 3), F(9, 10))):
            for retention, reveal_weight in ((F(49, 50), F(1, 100)), (F(999, 1000), F(1, 1000))):
                joint = strict_channel(pi, v, retention, reveal_weight)
                py = list(map(sum, zip(*joint)))
                assert list(map(sum, joint)) == pi
                assert all(mass > 0 for row in joint for mass in row)
                small_eigenvalue = retention**2 * reveal_weight
                # Exact Gram bilinear form on the centered indicators.
                for i, p in enumerate(pi):
                    for j, pj in enumerate(pi):
                        observed = sum(joint[i][y] * joint[j][y] / mass for y, mass in enumerate(py))
                        diagonal_part = p * ((i == j) - pj)
                        rare_i = p * (r if i == 0 else -1)
                        rare_j = pj * (r if j == 0 else -1)
                        expected = small_eigenvalue * diagonal_part
                        expected += (v - small_eigenvalue) * rare_i * rare_j / r
                        assert observed - p * pj == expected
                        comparisons += 1
                for step in range(1, 21):
                    amplitude = F(step, 20)
                    f = [1 + amplitude if i in group else 1 - amplitude for i in range(len(pi))]
                    tf = [sum(mass * value for mass, value in zip(column, f)) / p
                          for column, p in zip(zip(*joint), py)]
                    u = amplitude / root_r
                    for q in (2, 3, 4, 6):
                        observed = sum(p * value**q for p, value in zip(py, tf))
                        assert observed <= comparison_moment(r, v, u, q)
                        comparisons += 1
                    low_input_moment = sum(
                        p * x * sqrt_bound(x, upper=False) for p, x in zip(pi, f)
                    )
                    high, low = 1 + r * u, 1 - u
                    high_comparison_moment = (
                        high * sqrt_bound(high, upper=True) + r * low * sqrt_bound(low, upper=True)
                    ) / (1 + r)
                    assert low_input_moment > high_comparison_moment
                    comparisons += 1
    return comparisons


if __name__ == "__main__":
    count = check_thresholds() + check_channels()
    print(f"{count:,} exact threshold, Gram, and moment comparisons passed.")
