"""Replay the rational bounds for the bounded-height converse."""

from fractions import Fraction
import json
from pathlib import Path


def profile_bound(span):
    # State coordinates are the heights below the current top height.
    ratios = {
        (anchor, upper): Fraction(1)
        for anchor in range(1, span + 1)
        for upper in range(anchor)
    }
    worst = Fraction(4)  # The direct-edge case takes one additional peel.
    for anchor in range(span, 0, -1):
        for upper in range(anchor):
            before = ratios[anchor, upper]
            rate = Fraction(5, 6) if upper == 0 else Fraction(1, 3)
            after = 1 + before / rate
            worst = max(worst, after)
            for new_upper in range(upper + 1, anchor):
                key = (anchor, new_upper)
                ratios[key] = max(ratios[key], after)
            for blocker in range(upper):
                key = (upper, blocker)
                ratios[key] = max(ratios[key], before)
    return worst


def main():
    certificate_path = (
        Path(__file__).parent / "unlayered3" / "jq_certificates.json"
    )
    data = json.loads(certificate_path.read_text())
    d1 = Fraction(*data["d1"])
    d2 = Fraction(*data["d2"])
    delta = Fraction(*data["delta"])
    q = (1 - 2 * d2) ** 2
    alpha = (1 - 2 * d1) ** 2
    eta = alpha * q
    excess = 3 * eta - 1

    assert delta == Fraction(16429, 78125)
    assert eta == (1 - 2 * delta) ** 2
    assert q < Fraction(2, 5) and eta < q
    assert 0 < excess < Fraction(9, 1250)
    assert Fraction(5, 2) * eta < 1
    assert 3 * eta + 2 * eta * alpha < 1 + alpha
    # An MI inequality induces a random frontier replacement only when
    # its subset coefficients sum to at most one. Their sum here is c1.
    active_certificates = [
        cert for cert in data["certs"].values() if not cert["constant"]
    ]
    assert max(Fraction(*cert["c"][0]) for cert in active_certificates) == Fraction(
        7729, 8846
    )
    bound = profile_bound(3)
    assert bound == Fraction(784, 25)
    assert excess * bound < Fraction(1, 3)
    print(f"Height span 3: profile bound {bound}, cost {excess * bound} < 1/3.")
    print(f"Threshold bound: {delta}. All checks use exact fractions.")


if __name__ == "__main__":
    main()
