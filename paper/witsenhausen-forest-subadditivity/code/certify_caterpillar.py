#!/usr/bin/env python3
"""Certify the caterpillar's printed decimal inequalities using exact rational arithmetic.

The graph identities and the comparison of coding constructions are mathematical
inputs. This script certifies the Gaussian-period identities by cyclic
multiplication, the cubic root and theta enclosures, the rate comparisons,
and the associated capacity enclosures.
"""
from fractions import Fraction
from typing import NamedTuple


class Interval(NamedTuple):
    lower: Fraction
    upper: Fraction


def log_bounds_on_unit_interval(x: Fraction, terms: int = 32) -> Interval:
    """Natural log for 1 <= x <= 2, via the atanh series with a bounded tail."""
    if not 1 <= x <= 2:
        raise ValueError("argument must lie in [1, 2]")
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    # In the omitted terms 1/(2j+1) <= 1/(2*terms+1). Sum the geometric series.
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return Interval(partial, partial + tail)


def log2_bounds(x: Fraction) -> Interval:
    """Base-two log for x >= 1, reduced by exact powers of two."""
    if x < 1:
        raise ValueError("argument must be at least 1")
    exponent = 0
    while x >= 2:
        x /= 2
        exponent += 1
    numerator = log_bounds_on_unit_interval(x)
    denominator = log_bounds_on_unit_interval(Fraction(2))
    return Interval(
        exponent + numerator.lower / denominator.upper,
        exponent + numerator.upper / denominator.lower,
    )


def cubic(x: Fraction) -> Fraction:
    return x**3 + x**2 - 4 * x + 1


def enclose(interval: Interval, lower: str, upper: str) -> None:
    if not Fraction(lower) <= interval.lower <= interval.upper <= Fraction(upper):
        raise ArithmeticError(f"failed enclosure [{lower}, {upper}]")


def cyclic_product(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    result = [0] * 13
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[(i + j) % 13] += x * y
    return tuple(result)


def certify_gaussian_periods() -> None:
    """Prove the period identities by cyclic multiplication modulo 13."""
    cubes = {x**3 % 13 for x in range(1, 13)}
    cosets = [{a * x % 13 for x in cubes} for a in (1, 2, 4)]
    if cubes != {1, 5, 8, 12} or set.union(*cosets) != set(range(1, 13)):
        raise ArithmeticError("incorrect cubic-residue cosets")
    a, b, c = [tuple(int(x in coset) for x in range(13)) for coset in cosets]
    ab = cyclic_product(a, b)
    bc = cyclic_product(b, c)
    ca = cyclic_product(c, a)
    abc = cyclic_product(ab, c)
    unit = (1,) + (0,) * 12
    # At a primitive 13th root, constant coefficient vectors evaluate to
    # zero by the geometric sum over all 13 powers.
    first = tuple(a[i] + b[i] + c[i] + unit[i] for i in range(13))
    second = tuple(ab[i] + bc[i] + ca[i] + 4 * unit[i] for i in range(13))
    third = tuple(abc[i] + unit[i] for i in range(13))
    if any(len(set(coefficients)) != 1 for coefficients in (first, second, third)):
        raise ArithmeticError("Gaussian-period symmetric identities failed")


def certify_cubic_complement_charpoly() -> None:
    """Check the characteristic polynomial of the 13-vertex complement."""
    residues = {x**3 % 13 for x in range(1, 13)}
    first_row = tuple(int(i in residues) for i in range(13))
    power = (1,) + (0,) * 12
    traces = [13]
    for _ in range(13):
        # Powers of the circulant adjacency are cyclic convolutions.
        power = cyclic_product(power, first_row)
        traces.append(13 * power[0])

    # Integer coefficients of (x-4)(x^3+x^2-4x+1)^4, in descending order.
    coefficients = [1, -4]
    for _ in range(4):
        new = [0] * (len(coefficients) + 3)
        for i, a in enumerate(coefficients):
            for j, b in enumerate((1, 1, -4, 1)):
                new[i + j] += a * b
        coefficients = new

    # Newton's identities uniquely determine every coefficient from the traces.
    for k in range(1, 14):
        if k * coefficients[k] + sum(
            coefficients[k - j] * traces[j] for j in range(1, k + 1)
        ) != 0:
            raise ArithmeticError("incorrect cubic complement characteristic polynomial")


def main() -> None:
    certify_gaussian_periods()
    certify_cubic_complement_charpoly()
    # On x <= -2, p'(x) = (x+2)(3x-4)+4 >= 4, so this is the smallest root.
    root = Interval(Fraction("-2.651093409"), Fraction("-2.651093408"))
    if not root.upper < -2 or not cubic(root.lower) < 0 < cubic(root.upper):
        raise ArithmeticError("failed root isolation")
    for lower, upper in (
        ("0.27389055", "0.27389145"),
        ("1.37720255", "1.37720345"),
    ):
        if not cubic(Fraction(lower)) * cubic(Fraction(upper)) < 0:
            raise ArithmeticError("failed positive-root isolation")
    # x -> 1 - 4/x is increasing on this negative interval.
    theta = Interval(1 - 4 / root.lower, 1 - 4 / root.upper)
    enclose(theta, "2.50881135", "2.50881145")
    enclose(root, "-2.65109345", "-2.65109335")

    trivial = log2_bounds(Fraction(65, 4))
    # r1(F) + r2(C5) = (log2(845/4))/2.
    one_sided = Interval(*(b / 2 for b in log2_bounds(Fraction(845, 4))))
    strong_square = log2_bounds(Fraction(13))
    # R0(F) + r1(C5) >= log2(65/(2 theta(F))).
    spectral = log2_bounds(Fraction(65, 2) / theta.upper)
    caterpillar = Interval(*(b / 3 for b in log2_bounds(Fraction(4225, 2))))

    enclose(trivial, "4.022367", "4.022368")
    enclose(one_sided, "3.861403", "3.861404")
    enclose(strong_square, "3.700439", "3.700440")
    if spectral.lower < Fraction("3.695363"):
        raise ArithmeticError("spectral rate lower bound failed")
    enclose(caterpillar, "3.681578", "3.681579")
    if not caterpillar.upper < min(
        trivial.lower, one_sided.lower, strong_square.lower, spectral.lower
    ):
        raise ArithmeticError("strict rate comparison failed")

    if not Fraction("4.4721") ** 2 < 20:
        raise ArithmeticError("one-sided capacity lower bound failed")
    if not 2 * theta.upper < Fraction("5.0177"):
        raise ArithmeticError("spectral capacity upper bound failed")
    if not Fraction("5.06575") ** 3 < 130 < Fraction("5.06585") ** 3:
        raise ArithmeticError("caterpillar capacity rounding failed")

    print("PASS: exact characteristic polynomial, Gaussian periods, cubic roots and theta enclosures")
    print("PASS: caterpillar rate <= 3.681579 and < all four comparison rates")
    print("PASS: printed capacity enclosures and rounding")


if __name__ == "__main__":
    main()
