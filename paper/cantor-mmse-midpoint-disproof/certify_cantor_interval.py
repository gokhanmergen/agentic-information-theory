#!/usr/bin/env python3
"""Certify the finite bounds in Theorems 1 and 2 using Arb (python-flint 0.9.0).

Run: python certify_cantor_interval.py --jobs 4

The analytical reduction is in the manuscript. This program checks only the
finite Riemann and midpoint quadratures, the exact rational SNR cover, and
comparisons with the printed constants. The cover data were selected by a
floating-point search, which is unnecessary for checking the certificate.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx, fmpq


PRECISION = 128
C3_UPPER_PEAK_LOWER = "0.640861973342"
C3_LOWER_TROUGH_LOWER = "0.621017740525"
C3_LOWER_TROUGH_UPPER = "0.621592728651"
C4_UPPER_PEAK_LOWER = "0.53637197433"


def exact(value):
    """Enclose an integer or exact rational, including decimal strings."""
    q = Fraction(value)
    return arb(fmpq(q.numerator, q.denominator))


def require(condition, description):
    if not condition:
        raise ArithmeticError(f"Certificate failed: {description}")


def positive_square(x):
    # Arb's generic powering can be wider and can include negative values
    # when the input ball crosses zero. Monotonicity on |x| fixes the range.
    x = abs(x)
    lower, upper = x.lower(), x.upper()
    if lower < 0:
        lower = arb(0)
    return (lower * lower).union(upper * upper)


def atoms(base, m, r):
    """Exact equally weighted atoms of X_{m,r}."""
    denominator = 2 * base**r
    numerators = [1]
    increments = [(base - 1) * base**i * denominator for i in range(m)]
    increments += [2 * (base - 1) * base ** (r - i) for i in range(1, r + 1)]
    for step in increments:
        numerators += [x + step for x in numerators]
    numerators.sort()
    require(all(x + y == base**m * denominator
                for x, y in zip(numerators, reversed(numerators))),
            "exact symmetry of the atoms")
    require(0 < numerators[0] <= numerators[-1] < base**m * denominator,
            "atoms are inside the prescribed support")
    return [arb(fmpq(x, denominator)) for x in numerators]


def posterior(y, positions, outcomes, second_derivative):
    # No weights are dropped. The integration ranges keep all exponents
    # moderate, and Arb can represent very small weights without underflow.
    weights = [(-positive_square(y - x) / 2).exp() for x in positions]
    weight = sum(weights)
    require(weight > 0, "positive denominator in posterior moments")
    mean = sum(w * x for w, x in zip(weights, outcomes)) / weight
    deviations = [x - mean for x in outcomes]
    squares = [positive_square(x) for x in deviations]
    weighted_squares = [w * q for w, q in zip(weights, squares)]
    variance = sum(weighted_squares) / weight
    if not second_derivative:
        return weight * variance
    third = sum(q * x for q, x in zip(weighted_squares, deviations)) / weight
    fourth = sum(q * sq for q, sq in zip(weighted_squares, squares)) / weight
    return weight, mean, variance, third, fourth - 3 * positive_square(variance)


def quadrature(base, m, r, snr, h_den, padding, upper=False):
    """One-sided integral bound from the C² midpoint enclosure."""
    g = exact(snr)
    s = g.sqrt()
    outcomes = atoms(base, m, r)
    span = base**m
    h = exact(Fraction(1, h_den))
    center = s * span / 2
    cells = int(((center + exact(padding)) * h_den).upper().ceil().unique_fmpz())
    scale = 1 / ((2 * arb.pi()).sqrt() * len(outcomes))
    h3_24 = h**3 / 24
    total = arb(0)
    for k in range(cells):
        midpoint = center - h * (2 * k + 1) / 2
        region = (center - h * (k + 1)).union(center - h * k)

        # Translation cancels in the posterior deviations. Centering the
        # outcome near the observed point keeps the mean enclosure narrow.
        shift = (midpoint / s).mid()
        centered = [x - shift for x in outcomes]
        positions = [s * x for x in centered]
        y_mid = midpoint - s * shift
        y_box = region - s * shift
        f_mid = posterior(y_mid, positions, centered, False)
        weight, mean, var, third, fourth = posterior(y_box, positions, centered, True)
        z = s * mean - y_box
        fpp = weight * ((positive_square(z) + g * var - 1) * var
                        + 2 * s * z * third + g * fourth)
        enclosure = h * f_mid + h3_24 * fpp
        if upper:
            total += enclosure.upper()
        elif enclosure.lower() > 0:
            total += enclosure.lower()

    tail = arb(0)
    if upper:
        distance = cells * h - center
        require(distance > 0, "positive omitted-tail cutoff")
        tail = exact(Fraction(span**2, 4)) * (-positive_square(distance) / 2).exp()
    return 2 * g * (scale * total + tail), cells


def truncation_upper(snr, m, r):
    # M = 3. Use p_0(a) <= exp(-a²/2) in the Gaussian tail moments.
    g = exact(snr)
    c = g.sqrt() * 3**m
    a = c / 2
    p = (-positive_square(a) / 2).exp()
    m1 = (2 / arb.pi()).sqrt() * p
    m2 = p + a * m1
    cluster = 4 * m2 + 4 * c * m1 + positive_square(c) * p
    vmax = exact(Fraction(3 ** (2 * m), 4))
    # max(1, (g v - 1)²) is nondecreasing on v >= 0.
    fine_factor_upper = max(arb(1), positive_square(g * vmax - 1).upper())
    fine = g * exact(Fraction(1, 8 * 9**r)) * fine_factor_upper
    return cluster, fine


def period_cover():
    path = Path(__file__).with_name("c3_certificate_partition.txt")
    left = Fraction(1)
    cells = []
    for line in path.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        count, width, m, r, h_den = line.split()
        width = Fraction(width)
        require(width > 0 and width.denominator.bit_count() == 1, "dyadic width")
        require(int(count) > 0, "positive run length")
        for _ in range(int(count)):
            right = left + width
            cells.append((left, right, int(m), int(r), int(h_den)))
            left = right
    require(left == 9, "gap-free exact cover of [1, 9]")
    require(Counter(x[2:] for x in cells)
            == {(1, 4, 25): 17, (2, 4, 32): 147, (2, 4, 48): 467, (2, 4, 56): 105},
            "partition and quadrature counts")
    return cells


def period_lower(task):
    ctx.prec = PRECISION
    left, right, m, r, h_den = task
    point, count = quadrature(3, m, r, right, h_den, 5)
    floor = Fraction(C3_LOWER_TROUGH_LOWER)
    ratio = right / left
    required_value = floor * ratio / (1 - floor + floor * ratio)
    require(count > 0 and point > exact(required_value),
            f"finite midpoint comparison for [{left}, {right}]")
    v = point.lower()
    require(v > 0 and v < 1, "admissible single-crossing value")
    interval_bound = v / (v + exact(right / left) * (1 - v))
    require(interval_bound > exact(C3_LOWER_TROUGH_LOWER),
            f"period lower bound on [{left}, {right}]")
    return Fraction(str(interval_bound.lower().fmpq())), left, right


def verify_local():
    ctx.prec = PRECISION
    # The exact sample points, including the two finite Cantor bounds.
    peak, cells3 = quadrature(3, 2, 5, Fraction(11412365, 10000000), 70, Fraction(11, 2))
    require(cells3 == 722, "C3 peak quadrature cell count")
    require(peak > exact(C3_UPPER_PEAK_LOWER), "C3 peak witness")

    snr = Fraction(34851219, 10000000)
    trough, cells_trough = quadrature(3, 2, 7, snr, 40, 6, upper=True)
    require(cells_trough == 577, "C3 trough quadrature cell count")
    cluster, fine = truncation_upper(snr, 2, 7)
    require(trough < exact("0.6211518482"), "C3 finite-support upper bound")
    require(cluster < exact("1.74e-13"), "C3 cluster truncation")
    require(fine < exact("4.41e-4"), "C3 fine-tail truncation")
    require(trough + cluster + fine < exact(C3_LOWER_TROUGH_UPPER), "C3 trough witness")

    peak4, cells4 = quadrature(4, 1, 2, 1, 40, 4)
    require(cells4 == 240, "C4 quadrature cell count")
    require(peak4 > exact(C4_UPPER_PEAK_LOWER), "C4 peak witness")
    require(exact(C4_UPPER_PEAK_LOWER) > exact(Fraction(1, 2)), "C4 strict upper oscillation")

    log_dimension = arb(2).log() / arb(3).log()
    require(exact(C3_LOWER_TROUGH_UPPER) < exact("0.630929753571")
            and exact("0.630929753571") < log_dimension
            and log_dimension < exact(C3_UPPER_PEAK_LOWER), "C3 strict oscillation")

    # The comparison uses the exact printed bounds, not their binary floats.
    mid = (exact(C3_LOWER_TROUGH_LOWER) + exact(C3_UPPER_PEAK_LOWER)) / 2
    require(mid > exact("0.630939856933"), "C3 midpoint bound")
    require(mid - log_dimension > exact("1.010336e-5"), "C3 positive midpoint gap")

    cstar_closed = (arb(2).sqrt() * (-1 / arb(2).sqrt()).exp()
                    / (1 + arb(2).sqrt()).sqrt())
    require(cstar_closed > exact("0.448781124"), "closed-form c_* lower bound")
    require(cstar_closed / 2 > exact("0.22439056"), "half the closed-form c_* lower bound")
    require(arb(2).log() / arb(22).log() < exact("0.22424383"), "M = 22 threshold")

    s = exact(Fraction(3, 2))
    h = exact(Fraction(1, 125))
    total = arb(0)
    for k in range(1, 1001):
        x = h * k
        total += (-positive_square(x) / 2).exp() / (s.sqrt() * x).cosh()
    riemann = 2 * s * (-s / 2).exp() * h * total / (2 * arb.pi()).sqrt()
    require(riemann > exact("0.4772483159"), "1000-cell Riemann bound on c_*")
    require(2 * arb(2).log() / arb(19).log() < exact("0.4708178268"), "M = 19 threshold")
    print(f"C3 peak ({cells3} cells): {peak.lower()}", flush=True)
    print(f"C3 trough upper: {(trough + cluster + fine).upper()}", flush=True)
    print(f"C4 peak ({cells4} cells): {peak4.lower()}", flush=True)
    print(f"Riemann c_* lower: {riemann.lower()}", flush=True)
    print("Exact printed C3 midpoint-gap comparison passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--local-only", action="store_true", help="skip the 736-cell SNR cover")
    args = parser.parse_args()
    verify_local()
    if args.local_only:
        return
    cover = period_cover()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(period_lower, cover, chunksize=4))
    smallest, left, right = min(results)
    print(f"C3 period lower: {exact(smallest)} on [{left}, {right}] ({len(cover)} SNR intervals)")
    print("All finite certificate inequalities passed.")


if __name__ == "__main__":
    main()
