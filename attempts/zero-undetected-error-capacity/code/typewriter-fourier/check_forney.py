"""Enclose the explicit ternary typewriter Forney gains in Arb arithmetic."""

from fractions import Fraction

from flint import arb, ctx


def sum_mod_three_after_noise(pmf, crossover, length):
    """Update the law of the sum of the coordinates modulo three."""
    for _ in range(length):
        pmf = [
            (1 - crossover) * pmf[j] + crossover * pmf[(j - 1) % 3]
            for j in range(3)
        ]
    return pmf


def as_ball(value):
    return arb(value.numerator) / value.denominator


def gain_bits(crossover, length):
    # P(x) is constant on each coset of the sum modulo three.
    input_sum = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
    actual = sum_mod_three_after_noise(input_sum, crossover, length)
    symmetric = sum_mod_three_after_noise(input_sum, Fraction(1, 2), length)
    gain = -sum(
        as_ball(actual_mass) * as_ball(3 * symmetric_mass).log()
        for actual_mass, symmetric_mass in zip(actual, symmetric, strict=True)
    )
    return gain / (length * arb(2).log())


if __name__ == "__main__":
    cases = [
        (Fraction(2, 5), 4, Fraction("1e-5")),
        (Fraction(9, 20), 8, Fraction("1e-8")),
        (Fraction(49, 100), 34, Fraction("1e-25")),
    ]
    for crossover, length, lower_bound in cases:
        ctx.prec = 256
        value = gain_bits(crossover, length)
        print(f"epsilon={crossover} n={length} gain={value}")
        assert value > as_ball(lower_bound)
