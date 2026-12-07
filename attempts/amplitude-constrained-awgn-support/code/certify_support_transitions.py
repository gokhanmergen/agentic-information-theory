"""Validate local support transitions for peak-constrained unit-noise AWGN.

Run with Python and python-flint 0.8+. Seeds come from the transition table
beside this file. All tests use ball arithmetic with explicit quadrature error.
See the 2026-12-07 attempt for the error bound and optimality argument.
"""

import argparse
import json
from decimal import Decimal, ROUND_FLOOR
from pathlib import Path

from flint import arb, arb_mat, ctx

ctx.prec = 288
PAD_WIDTH = arb("1e-68")
PAD = arb(0, PAD_WIDTH)
SQRT_2PI = (2 * arb.pi()).sqrt()


def kernels(y, x, reflect):
    z = y - x
    phi = (-(z * z) / 2).exp() / SQRT_2PI
    values = [phi, z * phi, (z * z - 1) * phi]
    if reflect:
        z = -y - x
        phi = (-(z * z) / 2).exp() / SQRT_2PI
        values[0] += phi
        values[1] += z * phi
        values[2] += (z * z - 1) * phi
    return values


def integrals(a, v, odd, peak_bound):
    """Return stationarity, its Jacobian, event, event gradient, and i(A)."""
    mass_count = (len(v) + odd) // 2
    weights = v[:mass_count] + [1 - sum(v[:mass_count])]
    radii = ([arb(0)] if odd else []) + v[mass_count:] + [a]
    assert all(w >= arb("0.01") for w in weights)
    assert radii[0] >= 0 and a <= peak_bound <= 26
    step = 32 * peak_bound
    limit = peak_bound + 20
    assert all(x < y for x, y in zip(radii, radii[1:]))
    # Evaluate i and its first two derivatives at the support and at the origin.
    points = radii if odd else [arb(0)] + radii
    prefactors = [(-x * x / 2).exp() / 2 for x in radii]
    dim = len(v)
    sums = [[[arb(0) for _ in range(dim + 2)] for _ in range(3)] for _ in points]
    for k in range(limit * step + 1):
        y = arb(k) / step
        pair = []
        pair_derivative = []
        for x, factor in zip(radii, prefactors):
            exp = (x * y).exp()
            value = factor * (exp + 1 / exp)
            pair.append(value)
            pair_derivative.append(factor * y * (exp - 1 / exp) - x * value)
        mix = sum(w * g for w, g in zip(weights, pair))
        weight_ratios = [(g - pair[-1]) / mix for g in pair[:-1]]
        location_ratios = [w * d / mix for w, d in zip(weights[odd:], pair_derivative[odd:])]
        values = [mix.log()] + weight_ratios + location_ratios
        for x, point_sums in zip(points, sums):
            for row, kernel in zip(point_sums, kernels(y, x, k != 0)):
                for j, val in enumerate(values):
                    row[j] += kernel * val

    derivatives, jacobian = [], []
    for index, (x, point_sums) in enumerate(zip(points, sums)):
        # Conditional divergence is x^2/2 - E[log M(x+Z)].
        integ = [[s / step + PAD for s in row] for row in point_sums]
        density_derivatives = [x * x / 2 - integ[0][0],
                               x - integ[1][0], 1 - integ[2][0]]
        partials = [[-s for s in row[1:]] for row in integ]
        if index > 0:
            # Only nonzero evaluation points themselves move.
            coord = mass_count + index - 1
            partials[0][coord] += density_derivatives[1]
            partials[1][coord] += density_derivatives[2]
        derivatives.append(density_derivatives)
        jacobian.append(partials)

    ia, ja = derivatives[-1][0], jacobian[-1][0]
    first = int(not odd)
    residual = [d[0] - ia for d in derivatives[first:-1]]
    residual += [d[1] for d in derivatives[1:-1]]
    rows = [[v - w for v, w in zip(j[0], ja)] for j in jacobian[first:-1]]
    rows += [j[1] for j in jacobian[1:-1]]
    if odd:
        event, grad = derivatives[0][2], jacobian[0][2]
    else:
        event = derivatives[0][0] - ia
        grad = [v - w for v, w in zip(jacobian[0][0], ja)]
    return residual, rows, event, grad, ia


def column(x):
    return arb_mat([[a] for a in x])


def midpoint_matrix(rows):
    return arb_mat([[v.mid() for v in row] for row in rows])


def enclose(left, right, seed, odd, peak_bound):
    a0 = (left + right) / 2
    delta = arb(0, ((right - left) / 2).abs_upper())
    a = a0 + delta
    dim = len(seed)
    if dim == 0:
        _, _, event, gradient, _ = integrals(a, seed, odd, peak_bound)
        return [], event, gradient[-1]
    f, j, _, _, _ = integrals(a0, seed, odd, peak_bound)
    correction = midpoint_matrix([row[:-1] for row in j]).solve(column(f))
    center = [(s - correction[i, 0]).mid() for i, s in enumerate(seed)]
    f0, j0, event0, _, _ = integrals(a0, center, odd, peak_bound)
    inverse = midpoint_matrix([row[:-1] for row in j0]).inv()
    b = midpoint_matrix(inverse.tolist())
    displacement = b * column(f0)
    slope = b * column([row[-1] for row in j0])
    radii = [(abs(displacement[i, 0]) + abs(slope[i, 0]) * delta.rad()) * arb("1.5")
             + arb("1e-66") for i in range(dim)]
    offset = [arb(0, r.abs_upper()) for r in radii]
    box = [v + dv for v, dv in zip(center, offset)]

    _, j, _, grad, _ = integrals(a, box, odd, peak_bound)
    jx = arb_mat([row[:-1] for row in j])
    ja = column([row[-1] for row in j])
    identity = arb_mat([[int(i == k) for k in range(dim)] for i in range(dim)])
    linear = identity - b * jx
    image = -displacement - (b * ja) * delta + linear * column(offset)
    assert all(abs(image[i, 0]) < offset[i].rad() for i in range(dim))
    assert all(sum(abs(linear[i, k]) * offset[k].rad() for k in range(dim))
               < offset[i].rad() for i in range(dim))

    event = event0 + sum(g * d for g, d in zip(grad, offset + [delta]))
    tangent = (b * jx).solve(-(b * ja))
    derivative = grad[-1] + sum(grad[i] * tangent[i, 0] for i in range(dim))
    return box, event, derivative


def check_quadrature_budget():
    # In the common strip all conditional kernels and their derivatives
    # have the same absolute-integral bound, regardless of the peak.
    assert arb(1).cos() > arb(1) / 2
    strip_error = arb(122880) / ((64 * arb.pi()).exp() - 1)
    tail_error = arb(8 * 2048 * (20**2 + 2)) * arb(-200).exp()
    assert strip_error + tail_error < PAD_WIDTH


def certify_transition(state, endpoints, span):
    k = state["K"]
    odd = k % 2
    seed = [arb(state["w0"]).mid()] if odd else []
    seed += [(2 * arb(x)).mid() for x in state["pos_masses"][:-1]]
    seed += [arb(x).mid() for x in state["pos_atoms"][:-1]]
    lo, hi = map(arb, endpoints)
    # The bound is checked again by each integral evaluation.
    peak_bound = int(Decimal(endpoints[1])) + 1
    full, _, derivative = enclose(
        (lo - span).lower(), (hi + span).upper(), seed, odd, peak_bound)
    assert derivative > 0, (k, derivative)
    values = []
    for exact, sign in ((lo, -1), (hi, 1)):
        point, event, _ = enclose(exact, exact, seed, odd, peak_bound)
        assert all(parent.contains(child) for parent, child in zip(full, point))
        assert sign * event > 0, (k, exact, event)
        values.append(event)
    print(f"{k} to {k+1}: ({endpoints[0]}, {endpoints[1]})", flush=True)
    print(f"  slope lower {derivative.lower().str(10)}, "
          f"left {values[0].str(10)}, right {values[1].str(10)}", flush=True)


def certify_four_level_exclusion():
    # Dilate the same rational seven-level law for each lower endpoint.
    baseline = arb("6.28")
    weights = list(map(arb, ("0.072", "0.221", "0.283")))
    inner_radii = list(map(arb, ("1.50", "3.57")))

    def achievable(amplitude):
        law = weights + [r * amplitude / baseline for r in inner_radii]
        differences, _, _, _, at_peak = integrals(amplitude, law, odd=1, peak_bound=7)
        return at_peak + sum(w * d for w, d in zip(weights, differences[:3]))

    def binary(radius):
        return integrals(radius, [], odd=0, peak_bound=3)[-1]

    endpoints = ("5.87", "5.88", "5.90", "5.94", "6.02", "6.15", "6.28")
    for low, high in zip(endpoints, endpoints[1:]):
        lower, upper = arb(low), arb(high)
        cutoff = arb("0.295") * upper
        side_pairs = arb(2).log() + binary((upper - cutoff) / 2)
        center_pair = (2 + binary(cutoff).exp()).log()
        rate = achievable(lower)
        gaps = (rate - side_pairs, rate - center_pair)
        assert all(gap > arb("0.00009") for gap in gaps), (low, high, gaps)
        print(f"[{low}, {high}]: four-level exclusion margins "
              f"{gaps[0].str(8)}, {gaps[1].str(8)}", flush=True)

    gap = achievable(baseline) - arb(4).log()
    assert gap > arb("0.0005")
    print(f"At A=6.28, certified achievable excess over log(4): {gap}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=2)
    parser.add_argument("--last", type=int, default=32)
    args = parser.parse_args()
    if not 2 <= args.first <= args.last <= 32:
        parser.error("expected 2 <= first <= last <= 32")
    check_quadrature_budget()
    table = Path(__file__).with_name("transition-table") / "data" / "hp_transitions.json"
    seeds = {entry["state_at_transition"]["K"]: entry for entry in json.loads(table.read_text())}
    brackets = {
        5: ("5.058075232", "5.058075234"),
        6: ("6.039831246", "6.039831248"),
        7: ("6.978959427", "6.978959430"),
        8: ("7.88347985950", "7.88347985972"),
    }
    for k in range(args.first, args.last + 1):
        entry = seeds[k]
        if k in brackets:
            endpoints = brackets[k]
            span = arb("0.0000000001" if k == 8 else "0.00000002")
        else:
            unit = Decimal("1e-21" if k <= 17 else "1e-25")
            left = Decimal(entry["A_star"]).quantize(unit, rounding=ROUND_FLOOR)
            endpoints = (str(left), str(left + unit))
            span = arb(str(unit))
        certify_transition(entry["state_at_transition"], endpoints, span)

    certify_four_level_exclusion()


if __name__ == "__main__":
    main()
