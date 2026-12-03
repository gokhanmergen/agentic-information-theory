"""Exact rational enclosures for the exponential sensor constants in Proposition 1."""

from fractions import Fraction


def log_bounds(x: Fraction, terms: int = 128) -> tuple[Fraction, Fraction]:
    """Enclose log(x) with an atanh series and a geometric bound on its tail."""
    assert x >= 1 and terms > 0
    z = (x - 1) / (x + 1)
    z_squared = z * z
    power = z
    total = Fraction(0)
    for k in range(terms):
        total += 2 * power / (2 * k + 1)
        power *= z_squared
    tail = 2 * power / ((2 * terms + 1) * (1 - z_squared))
    return total, total + tail


def confirm_inside(
    value_lo: Fraction, value_hi: Fraction, display_lo: str, display_hi: str
) -> None:
    """Check and print an outward decimal enclosure."""
    assert Fraction(display_lo) <= value_lo <= value_hi <= Fraction(display_hi)
    print(f"[{display_lo}, {display_hi}]")


def main() -> None:
    # f(r) = r - 1 - log(r) is strictly increasing for r > 1.
    r_lo = Fraction("13.61086863")
    r_hi = Fraction("13.61086864")
    log_lo, _ = log_bounds(r_lo)
    _, log_hi = log_bounds(r_hi)
    assert r_lo - 1 - log_lo < 10 < r_hi - 1 - log_hi

    # Reverse divergence is d = 1/r - 1 + log(r).
    d_lo, d_hi = 1 / r_hi - 1 + log_lo, 1 / r_lo - 1 + log_hi
    assert 0 < d_lo <= d_hi < 2

    print("rate r")
    confirm_inside(r_lo, r_hi, "13.61086863", "13.61086864")
    print("reverse divergence d")
    confirm_inside(d_lo, d_hi, "1.68433933", "1.68433934")
    print("reciprocal 1/d")
    confirm_inside(1 / d_hi, 1 / d_lo, "0.59370459", "0.59370460")


if __name__ == "__main__":
    main()
