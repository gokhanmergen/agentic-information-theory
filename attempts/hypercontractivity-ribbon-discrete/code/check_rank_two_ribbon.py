"""Exact finite checks for the rank-two hypercontractivity attempt."""

from fractions import Fraction as Q
from itertools import product


def expectation(law, function):
    return sum(weight * function(value) for value, weight in law)


def centered_two_point(left, right):
    return [(-left, right / (left + right)), (right, left / (left + right))]


def check_moment_comparison():
    endpoints = tuple(map(Q, ["1/3", "1/2", "1", "3/2", "2"]))
    fractions = tuple(Q(j, 4) for j in range(1, 5))
    checks = 0
    for a, b, left, right, mix in product(
        endpoints, endpoints, fractions, fractions, fractions
    ):
        original = [
            (value, weight * portion)
            for portion, law in (
                (mix, centered_two_point(a * left, b * right)),
                (1 - mix, centered_two_point(a, b)),
            )
            for value, weight in law
        ]
        variance = expectation(original, lambda u: u**2)
        upper = centered_two_point(variance / b, b)
        lower = centered_two_point(a, variance / a)
        for law in (original, upper, lower):
            assert all(-a <= value <= b and weight >= 0 for value, weight in law)
            assert expectation(law, lambda _: 1) == 1
            assert expectation(law, lambda u: u) == 0
            assert expectation(law, lambda u: u**2) == variance
        for fraction, exponent in product(fractions, range(3, 9)):
            for t, first, last in (
                (fraction / a, lower, upper),
                (-fraction / b, upper, lower),
            ):
                first_moment = expectation(first, lambda u: (1 + t * u)**exponent)
                observed = expectation(original, lambda u: (1 + t * u)**exponent)
                last_moment = expectation(last, lambda u: (1 + t * u)**exponent)
                assert first_moment <= observed <= last_moment
                checks += 1
    return checks


def z_moment(variance, t, exponent):
    posterior = centered_two_point(variance, Q(1))
    return expectation(posterior, lambda u: (1 + t * u)**exponent)


def check_thresholds():
    lower3, upper3 = Q("0.485868"), Q("0.485869")
    lower4, upper4 = Q("0.295597"), Q("0.295598")

    def cubic_test_polynomial(v):
        return v**4 + 4 * v**2 - 1

    def quartic_test_polynomial(v):
        return v**3 + v**2 + 3 * v - 1

    assert cubic_test_polynomial(lower3) < 0 < cubic_test_polynomial(upper3)
    assert quartic_test_polynomial(lower4) < 0 < quartic_test_polynomial(upper4)

    t = Q("0.346")
    assert z_moment(upper3, t, 3)**2 > (1 + t**2)**3
    t = 2 * upper4 / (1 + upper4**2)
    assert 0 < t < 1 and z_moment(upper4, t, 4) > (1 + t**2)**2

    t = Q(1, 4)
    assert z_moment(Q(1, 2), t, 3) == Q(281, 256)
    assert Q(281, 256)**2 > (1 + t**2)**3

    for v in [Q(j, 25) for j in range(1, 26)]:
        for t in (Q(j, 20) for j in range(21)):
            assert z_moment(v, t, 3) == 1 + 3 * v * t**2 + v * (1 - v) * t**3
            assert (
                z_moment(v, t, 4) - (1 + t**2)**2
                == t**2 * (
                    6 * v - 2 + 4 * v * (1 - v) * t
                    - (1 - v) * (1 + v**2) * t**2
                )
            )
    return 2 * 25 * 21 + 6


def check_large_exponents():
    checks = 0
    for exponent in (64, 80, 100):
        leading_term = Q(1, 2)**(exponent // 2)
        lower = leading_term * (1 - Q(9, 10)**(exponent // 2))
        upper = leading_term / (1 - leading_term)
        assert (exponent - 1) * Q(4, 3)**(exponent - 2) * lower <= 1
        assert z_moment(2 * upper, Q(1), exponent) > 2**(exponent // 2)
        for j in range(101):
            t = Q(j, 100)
            assert z_moment(lower, t, exponent) <= (1 + t**2)**(exponent // 2)
            checks += 1
        checks += 2
    return checks


if __name__ == "__main__":
    print(f"Exact moment comparisons: {check_moment_comparison():,}")
    print(f"Exact threshold checks: {check_thresholds():,}")
    print(f"Exact large-exponent checks: {check_large_exponents():,}")
