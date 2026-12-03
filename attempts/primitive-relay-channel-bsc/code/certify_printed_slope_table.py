#!/usr/bin/env python3
"""Check the printed finite-block slope table against certified endpoints.

Run with mpmath 1.4.1 and NumPy installed. The existing finite-block
certificate computes the interval endpoints. Here the comparisons against the
printed decimal bounds use exact rationals. The Monte Carlo check is skipped.
"""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


TABLE = (
    ("0.05", "0.05", 3, 4000, "0.746093", "0.447514", "1.969e-6"),
    ("0.10", "0.05", 4, 2000, "0.608112", "0.390244", "6.575e-5"),
    ("0.10", "0.05", 4, 6000, "0.835168", "0.390244", "2.711e-7"),
    ("0.10", "0.025", 5, 20000, "0.873039", "0.390244", "1.089e-6"),
    ("0.25", "0.03", 7, 5000, "0.738817", "0.200000", "9.073e-6"),
    ("0.40", "0.01", 15, 5000, "0.392737", "0.038462", "8.125e-6"),
)


def exact_endpoint(point_interval):
    lower, upper = point_interval._mpi_
    if lower != upper:
        raise ValueError("Expected an interval endpoint.")
    sign, mantissa, exponent, _ = lower
    return (-1 if sign else 1) * mantissa * Fraction(2)**exponent


def main():
    source = Path(__file__).with_name("wave1-nit") / "certify_theorem1_slope1.py"
    certificate_module = run_path(str(source))
    certificate = certificate_module["certify_nonasymptotic_slope"]
    iv = certificate_module["iv"]
    for p, delta, k_guard, n, slope_lower, cf_upper, pipe_lower in TABLE:
        p_iv = iv.mpf(p)
        c = iv.log((1 - p_iv) / p_iv) / iv.log(2)
        unrounded_radius = n * (p_iv - iv.mpf(delta) / c)
        if exact_endpoint(unrounded_radius.a) // 1 != exact_endpoint(unrounded_radius.b) // 1:
            raise RuntimeError(f'The decoding radius floor is ambiguous for p={p}, n={n}.')
        slope_bound, _, pipe_bound = certificate(p, delta, k_guard, n)
        k = 1 - 2 * Fraction(p)
        if (
            exact_endpoint(slope_bound) < Fraction(slope_lower)
            or k * k / (1 + k * k) > Fraction(cf_upper)
            or exact_endpoint(pipe_bound) < Fraction(pipe_lower)
        ):
            raise RuntimeError(f"A printed bound failed for p={p}, n={n}.")
    print("All six manuscript Table I rows passed exact endpoint comparisons.")


if __name__ == "__main__":
    main()
