"""Certify finite closed-form cascade and erasure evaluations with Arb balls.

Requires python-flint==0.8.0. Each comparison proves that the entire enclosing
ball satisfies the stated inequality. All scalar inputs are exact rationals.
"""

from fractions import Fraction

from flint import arb, ctx, fmpq


ctx.prec = 192


def rational(value: str | int) -> arb:
    fraction = Fraction(value)
    return arb(fmpq(fraction.numerator, fraction.denominator))


def gaussian_tail_moment(sigma: arb, limit: arb) -> arb:
    """2 sigma² [t phi(t) + Phi(-t)], evaluated without tail cancellation."""
    t = limit / sigma
    phi = (-t**2 / 2).exp() / (2 * arb.pi()).sqrt()
    survival = (t / arb(2).sqrt()).erfc() / 2
    return 2 * sigma**2 * (t * phi + survival)


def half_log2(x: arb) -> arb:
    assert x > 0
    return x.log() / (2 * arb(2).log())


def bounds(delta: str, limit: int) -> dict[str, arb]:
    grid = rational(delta)
    extent = rational(limit)
    sqrt2 = arb(2).sqrt()

    tx = gaussian_tail_moment(arb(1), extent)
    ty = gaussian_tail_moment(sqrt2, extent)
    tz = gaussian_tail_moment(1 / sqrt2, extent / 2)
    ex = (grid**2 / 4 + tx).sqrt()
    ey = (grid**2 / 4 + ty).sqrt()
    ez = (grid**2 / 4 + tz / 4).sqrt()

    # v0 uses 2^(-2 R1) = 1 / r1_argument exactly.
    r1_argument = 1 + 2 * (1 / sqrt2 + ex + ey / 2)**2
    r1 = half_log2(r1_argument)
    r2 = half_log2(1 + 8 * (rational("0.625").sqrt() + ex / 2 + ey / 4)**2)
    dg = (rational("0.5") + ex / 2 + ey / 4 + ez + ex)**2
    v0 = 1 / (2 * r1_argument)
    slack = dg - v0
    assert slack > 0
    basic = half_log2(v0**2 / slack)
    add = half_log2(1 + 1 / r1_argument)
    epi = basic + add
    return {
        "tx": tx,
        "ty": ty,
        "tz": tz,
        "ex": ex,
        "ey": ey,
        "ez": ez,
        "r1": r1,
        "dg": dg,
        "v0": v0,
        "slack": slack,
        "r2": r2,
        "basic": basic,
        "add": add,
        "epi": epi,
        "gap_basic": basic - r2,
        "gap_epi": epi - r2,
    }


def certify_explicit_row() -> None:
    row = bounds("0.005", 9)
    upper = {
        "tx": "2e-8", "ty": "2e-8", "tz": "2e-8",
        "ex": "0.00250001", "ey": "0.00250334", "ez": "0.00250021",
        "r1": "0.50383", "dg": "0.25693", "slack": "0.00825",
        "r2": "1.29534",
    }
    lower = {
        "v0": "0.24867", "basic": "1.45337", "add": "0.29120",
        "epi": "1.74457", "gap_basic": "0.15803", "gap_epi": "0.44924",
    }
    for key, limit in upper.items():
        assert row[key] < rational(limit), (key, row[key], limit)
        print(f"{key} < {limit}")
    for key, limit in lower.items():
        assert row[key] > rational(limit), (key, row[key], limit)
        print(f"{key} > {limit}")


def certify_display_table() -> None:
    # Table I presents nearest five-decimal roundings of the bound formulas.
    entries = [
        ("0.01", 8, "0.50770 0.01663 1.29821 0.93971 -0.35851 -0.06858"),
        ("0.005", 9, "0.50383 0.00825 1.29533 1.45337 0.15804 0.44925"),
        ("0.002", 10, "0.50153 0.00329 1.29362 2.12136 0.82774 1.11971"),
        ("0.001", 10, "0.50077 0.00164 1.29305 2.62364 1.33059 1.62281"),
        ("0.0005", 11, "0.50038 0.00082 1.29277 3.12482 1.83205 2.12441"),
        ("0.0001", 12, "0.50008 0.00016 1.29254 4.28671 2.99417 3.28662"),
    ]
    round_half = rational("0.000005")
    keys = ("r1", "slack", "r2", "basic", "gap_basic", "gap_epi")
    for delta, limit, decimals in entries:
        row = bounds(delta, limit)
        for key, decimal in zip(keys, decimals.split(), strict=True):
            mid = rational(decimal)
            assert mid - round_half < row[key] < mid + round_half, (delta, key, row[key])
        print(f"Table I at Delta={delta}: all six roundings certified")


def binary_entropy(p: arb) -> arb:
    assert 0 < p < 1
    return -(p * p.log() + (1 - p) * (1 - p).log()) / arb(2).log()


def certify_erasure_table() -> None:
    entries = [
        ("0.50", "0.125", "0.09436 0.59436 0.73229 1.00000 0.13793 0.03538"),
        ("0.50", "0.050", "0.26550 0.76550 0.81740 1.00000 0.05190 0.00298"),
        ("0.40", "0.100", "0.07549 0.67549 0.79856 1.00000 0.12307 0.03396"),
        ("0.80", "0.200", "0.15098 0.35098 0.47512 1.00000 0.12414 0.02264"),
    ]
    unit = rational("0.00001")
    for erasure, distortion, decimals in entries:
        eps = rational(erasure)
        q = rational(distortion) / eps
        hq = binary_entropy(q)
        outer = 1 - eps * hq
        relay = 1 - hq + binary_entropy((1 - eps) * q)
        universal = 16 * eps * (1 - eps) * q**3 * (1 - q) * (1 - hq) / (1 - 2*q)**2
        row = (eps * (1 - hq), outer, relay, arb(1), relay - outer, universal)
        for idx, (value, decimal) in enumerate(zip(row, decimals.split(), strict=True)):
            printed = rational(decimal)
            if idx == len(row) - 1:
                assert printed < value < printed + unit, (erasure, distortion, idx, value)
            else:
                assert printed - unit / 2 < value < printed + unit / 2, (
                    erasure, distortion, idx, value
                )
        print(f"Table III at (epsilon, D)=({erasure}, {distortion}): all six roundings certified")


if __name__ == "__main__":
    certify_explicit_row()
    certify_display_table()
    certify_erasure_table()
