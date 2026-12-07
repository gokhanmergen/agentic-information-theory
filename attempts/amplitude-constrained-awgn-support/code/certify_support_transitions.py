"""Validate local support transitions for peak-constrained unit-noise AWGN.

Run with Python and python-flint 0.8+. Seeds come from the transition table
beside this file. All tests use ball arithmetic with explicit quadrature error.
See the 2026-12-07 attempt for the error bound and optimality argument.
"""

import json
from pathlib import Path

from flint import arb, arb_mat, ctx

ctx.prec = 96
STEP = 128
LIMIT = 24
PAD_WIDTH = arb("1e-20")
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


def integrals(a, v, odd):
    """Return stationarity, its Jacobian, event, event gradient, and i(A)."""
    mass_count = (len(v) + odd) // 2
    weights = v[:mass_count] + [1 - sum(v[:mass_count])]
    radii = ([arb(0)] if odd else []) + v[mass_count:] + [a]
    assert all(w > 0 for w in weights) and weights[-1] >= arb("0.1")
    assert radii[0] >= 0 and a <= 8
    assert all(x < y for x, y in zip(radii, radii[1:]))
    # Evaluate i and its first two derivatives at the support and at the origin.
    points = radii if odd else [arb(0)] + radii
    prefactors = [(-x * x / 2).exp() / 2 for x in radii]
    dim = len(v)
    sums = [[[arb(0) for _ in range(dim + 2)] for _ in range(3)] for _ in points]
    for k in range(LIMIT * STEP + 1):
        y = arb(k) / STEP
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
        integ = [[s / STEP + PAD for s in row] for row in point_sums]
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


def enclose(left, right, seed, odd):
    a0 = (left + right) / 2
    delta = arb(0, ((right - left) / 2).abs_upper())
    a = a0 + delta
    dim = len(seed)
    f, j, _, _, _ = integrals(a0, seed, odd)
    correction = midpoint_matrix([row[:-1] for row in j]).solve(column(f))
    center = [(s - correction[i, 0]).mid() for i, s in enumerate(seed)]
    f0, j0, event0, _, _ = integrals(a0, center, odd)
    inverse = midpoint_matrix([row[:-1] for row in j0]).inv()
    b = midpoint_matrix(inverse.tolist())
    displacement = b * column(f0)
    slope = b * column([row[-1] for row in j0])
    radii = [(abs(displacement[i, 0]) + abs(slope[i, 0]) * delta.rad()) * arb("1.5")
             + arb("1e-15") for i in range(dim)]
    offset = [arb(0, r.abs_upper()) for r in radii]
    box = [v + dv for v, dv in zip(center, offset)]

    _, j, _, grad, _ = integrals(a, box, odd)
    jx = arb_mat([row[:-1] for row in j])
    ja = column([row[-1] for row in j])
    identity = arb_mat([[int(i == k) for k in range(dim)] for i in range(dim)])
    linear = identity - b * jx
    image = -displacement - (b * ja) * delta + linear * column(offset)
    assert all(abs(image[i, 0]) < offset[i].rad() for i in range(dim))
    assert all(sum(abs(linear[i, k]) * offset[k].rad() for k in range(dim))
               < offset[i].rad() for i in range(dim))

    event = event0 + sum(g * d for g, d in zip(grad, offset + [delta]))
    tangent = jx.solve(-ja)
    derivative = grad[-1] + sum(grad[i] * tangent[i, 0] for i in range(dim))
    return box, event, derivative


def check_quadrature_budget():
    # The proof bounds the mass on each horizontal line by 3e18.
    assert arb(1).cos() > arb(1) / 2 and arb(32).exp() < arb("1e14")
    strip_error = arb("6e18") / ((arb.pi() * STEP / 4).exp() - 1)
    tail_start = LIMIT - 8
    tail_error = arb("8e17") * (tail_start**2 + 2) * (-arb(tail_start**2) / 2).exp()
    assert strip_error + tail_error < PAD_WIDTH


def main():
    check_quadrature_budget()
    table = Path(__file__).with_name("transition-table") / "data" / "hp_transitions.json"
    seeds = {entry["state_at_transition"]["K"]: entry["state_at_transition"]
             for entry in json.loads(table.read_text())}
    brackets = {
        5: ("5.058075232", "5.058075234"),
        6: ("6.039831246", "6.039831248"),
        7: ("6.978959427", "6.978959430"),
        8: ("7.88347985950", "7.88347985972"),
    }
    for k, endpoints in brackets.items():
        state = seeds[k]
        odd = k % 2
        seed = [arb(state["w0"]).mid()] if odd else []
        seed += [(2 * arb(x)).mid() for x in state["pos_masses"][:-1]]
        seed += [arb(x).mid() for x in state["pos_atoms"][:-1]]
        lo, hi = map(arb, endpoints)
        span = arb("0.0000000001" if k == 8 else "0.00000002")
        full, _, derivative = enclose(
            (lo - span).lower(), (hi + span).upper(), seed, odd)
        assert derivative > 0, derivative
        print(f"{k} to {k+1}, profiled derivative in [{derivative.lower()}, {derivative.upper()}]")
        for exact, sign in ((lo, -1), (hi, 1)):
            point, event, _ = enclose(exact, exact, seed, odd)
            assert all(parent.contains(child) for parent, child in zip(full, point))
            assert sign * event > 0, (exact, event)
            print(f"  event at {exact.mid()}: [{event.lower()}, {event.upper()}]")
    # A feasible seven-level input already beats four noiseless levels at 6.28.
    x = list(map(arb, ("0.072", "0.221", "0.283", "1.50", "3.57")))
    differences, _, _, _, at_peak = integrals(arb("6.28"), x, odd=1)
    rate = at_peak + sum(w * d for w, d in zip(x[:3], differences[:3]))
    gap = rate - arb(4).log()
    assert gap > arb("0.0005")
    print(f"At A=6.28, certified achievable excess over log(4): {gap}")


if __name__ == "__main__":
    main()
