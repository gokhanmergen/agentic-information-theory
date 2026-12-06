"""Check the explicit FIFO feedback optimizer for two exponential service rates."""

from fractions import Fraction
from math import exp, expm1, log, sqrt

from scipy.integrate import quad
from scipy.optimize import brentq


HEAVY_TRAFFIC_FRACTION = 1e-6


def integrate(function, lower, upper):
    return quad(function, lower, upper, epsabs=3e-12, epsrel=3e-12)[0]


def check_exponential_branch():
    count = 0
    for slow, fast in [(Fraction(1), Fraction(2)), (Fraction(3, 4), Fraction(3, 2)),
                       (Fraction(1, 5), Fraction(9))]:
        for mix in [Fraction(1, 9), Fraction(1, 2), Fraction(7, 8)]:
            f0 = mix * slow + (1 - mix) * fast
            gamma = slow * fast / f0
            service_mean = mix / slow + (1 - mix) / fast
            for rate in [slow / 10, slow / 2, slow]:
                atom = rate / f0
                slow_residue = atom * (slow - rate) * (fast - rate) / (gamma - rate)
                fast_residue = atom * (slow - gamma) * (fast - gamma) / (rate - gamma)
                assert atom > 0 and slow_residue >= 0 and fast_residue > 0
                assert atom + slow_residue / rate + fast_residue / gamma == 1
                assert slow_residue / rate**2 + fast_residue / gamma**2 == 1 / rate - service_mean
                count += 3
                for s in [Fraction(0), rate, gamma, 2 * fast]:
                    service_transform = mix * slow / (s + slow) + (1 - mix) * fast / (s + fast)
                    wait_transform = atom + slow_residue / (s + rate) + fast_residue / (s + gamma)
                    assert service_transform * wait_transform == rate / (s + rate)
                    count += 1
    return count


def check_compact_branch(slow, fast, mix, fraction):
    f0 = mix * slow + (1 - mix) * fast
    c = mix * slow / f0
    gamma = slow * fast / f0
    t = c + fraction * (1 - c)
    gap = fast - slow

    def service(y):
        return mix * slow * exp(-slow * y) + (1 - mix) * fast * exp(-fast * y)

    def tail_hazard(y, weight=t):
        decay = exp(-gap * y)
        return slow + gap * (1 - weight) * decay / (weight + (1 - weight) * decay)

    low_slope = integrate(lambda y: slow * exp(-slow * y) * tail_hazard(y), 0, float("inf"))
    high_slope = integrate(lambda y: fast * exp(-fast * y) * tail_hazard(y), 0, float("inf"))
    slope = mix * low_slope + (1 - mix) * high_slope
    coefficient = (high_slope - slope) * (fast - gamma) / fast
    source = c * (fast - gamma)

    def cutoff_integrand(u):
        return exp((slope - gamma) * u - (coefficient / gamma) * expm1(-gamma * u))

    def cutoff_equation(d):
        return source * integrate(cutoff_integrand, 0, d) - (t - c)

    upper = 1 / slow
    while cutoff_equation(upper) < 0:
        upper *= 2
    cutoff = brentq(cutoff_equation, 0, upper, xtol=1e-14)

    def interior_hazard(y):
        return slope + coefficient * exp(gamma * (y - cutoff))

    def shape(y):
        if y <= cutoff:
            integrated_hazard = slope * y + (coefficient / gamma) * (
                exp(gamma * (y - cutoff)) - exp(-gamma * cutoff)
            )
            return exp(-integrated_hazard)
        delay = y - cutoff
        return shape(cutoff) * (t * exp(-slow * delay) + (1 - t) * exp(-fast * delay))

    endpoint_shape = shape(cutoff)
    normalizer = integrate(shape, 0, cutoff) + endpoint_shape * (t / slow + (1 - t) / fast)

    def output(y):
        return shape(y) / normalizer

    atom = 1 / (f0 * normalizer)

    def slow_fraction(y):
        return c + source * integrate(
            lambda u: exp((slope - gamma) * u
                          - (coefficient / gamma) * exp(gamma * (y - cutoff))
                          * expm1(-gamma * u)),
            0, y,
        )

    def wait(y):
        return output(y) * (fast - gap * slow_fraction(y) - interior_hazard(y)) / f0

    def cross_entropy(w):
        def integrand(s):
            y = w + s
            if y <= cutoff:
                return -service(s) * log(output(y))
            delay = y - cutoff
            return service(s) * (
                -log(output(cutoff)) + slow * delay
                - log(t + (1 - t) * exp(-gap * delay))
            )

        split = max(0, cutoff - w)
        return integrate(integrand, 0, split) + integrate(integrand, split, float("inf"))

    mass = atom + integrate(wait, 0, cutoff)
    budget = integrate(lambda y: y * wait(y), 0, cutoff)
    output_mean = (integrate(lambda y: y * shape(y), 0, cutoff)
                   + endpoint_shape * (t * (cutoff / slow + 1 / slow**2)
                                       + (1 - t) * (cutoff / fast + 1 / fast**2))) / normalizer
    service_mean = mix / slow + (1 - mix) / fast
    assert abs(mass - 1) < 3e-10
    assert abs(output_mean - service_mean - budget) < 3e-10
    assert abs(slow_fraction(cutoff) - t) < 3e-10
    assert 0 < budget < 1 / slow - service_mean

    offset = cross_entropy(0)
    for step in range(13):
        y = (step / 12) * cutoff
        assert wait(y) > 0
        assert abs(cross_entropy(y) - offset - slope * y) < 3e-10
    for w in [cutoff * i / 10 for i in range(1, 31)]:
        actual = atom * service(w) + integrate(
            lambda u: service(w - u) * wait(u), 0, min(w, cutoff)
        )
        assert abs(actual - output(w)) < 3e-10
    for extra in [0.1 / fast, 0.5 / fast, 1 / slow, 5 / slow]:
        w = cutoff + extra
        assert cross_entropy(w) < offset + slope * w

    if fraction == HEAVY_TRAFFIC_FRACTION:
        high_slope_at_zero = integrate(
            lambda y: fast * exp(-fast * y) * tail_hazard(y, c), 0, float("inf")
        )
        coefficient_at_zero = (high_slope_at_zero - f0) * (fast - gamma) / fast
        density_at_zero = tail_hazard(0, c) - f0 - coefficient_at_zero
        slope_derivative = integrate(
            lambda y: -service(y) * gap * exp(-gap * y) / (c + (1 - c) * exp(-gap * y))**2,
            0, float("inf"),
        )
        predicted = -slope_derivative * source * sqrt(2 / density_at_zero)
        actual = (f0 - slope) / sqrt(budget)
        assert abs(actual / predicted - 1) < 0.0002

    information = offset + slope * budget - cross_entropy_service(service)
    return slope, cutoff, budget, information


def cross_entropy_service(service):
    def integrand(y):
        density = service(y)
        return -density * log(density) if density > 0 else 0.0

    return integrate(integrand, 0, float("inf"))


def main():
    print(f"{check_exponential_branch()} exact rational branch checks")
    count = 0
    fractions = [HEAVY_TRAFFIC_FRACTION, 0.0001, 0.001, 0.01, 0.1, 0.35, 0.6, 0.8, 0.95, 0.99]
    for slow, fast, mix in [(1, 2, 0.5), (0.75, 1.5, 0.5), (0.2, 9, 0.125),
                           (1, 1.01, 0.7), (1, 4, 0.9), (2, 7, 0.17)]:
        last_slope, last_cutoff, last_budget = float("inf"), 0, 0
        for fraction in fractions:
            slope, cutoff, budget, information = check_compact_branch(slow, fast, mix, fraction)
            assert slope < last_slope and cutoff > last_cutoff and budget > last_budget
            last_slope, last_cutoff, last_budget = slope, cutoff, budget
            if (slow, fast, mix) == (0.75, 1.5, 0.5) and fraction in [0.1, 0.35, 0.6, 0.8, 0.95]:
                print(f"nu={slope:.9f} cutoff={cutoff:.9f} m={budget:.9f} I={information:.9f}")
            count += 1
    print(f"{count} compact-branch numerical cases passed")


if __name__ == "__main__":
    main()
