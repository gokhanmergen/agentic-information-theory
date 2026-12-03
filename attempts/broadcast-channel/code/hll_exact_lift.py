#!/usr/bin/env python3
"""Evaluate the exact selector-conditioned HLL two-letter witness with Arb.

Run with Python and python-flint installed. The output assumes the independently
certified one-letter base dual bound B_T < T12 from the HLL attempt.
"""
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "marton-inner-bound-tightness" / "code" / "lifting"))
import lifted_instance_arb as lift


def entropy_of(joint, coordinates):
    marginal = defaultdict(Fraction)
    for outcome, probability in joint.items():
        marginal[tuple(outcome[i] for i in coordinates)] += probability
    assert sum(marginal.values()) == 1
    return lift.H(marginal.values())


def selector_rows(channel, selector):
    if selector is None:
        return channel
    return [[Fraction(x != selector), Fraction(x == selector)] for x in range(3)]


def output_terms(channel, selectors, private_coordinate):
    t1, t2 = (selector_rows(channel, s) for s in selectors)
    joint = defaultdict(Fraction)
    for q, wc, u, v, x1, x2, numerator in lift.FG.load_table():
        mixture_weight = [lift.MU, 1 - lift.MU][q]
        probability = mixture_weight * Fraction(numerator, 10**12)
        for y1, p1 in enumerate(t1[x1]):
            for y2, p2 in enumerate(t2[x2]):
                joint[q, wc, u, v, y1, y2] += probability * p1 * p2
    w = (0, 1)
    y = (4, 5)
    private = (private_coordinate,)
    hw = entropy_of(joint, w)
    hwy = entropy_of(joint, w + y)
    common_information = hw + entropy_of(joint, y) - hwy
    private_information = (hwy + entropy_of(joint, w + private) - hw
                           - entropy_of(joint, w + y + private))
    return common_information, private_information


def dual_at_reference():
    p = lift.MD.PSTAR
    ya = [sum(p[x] * lift.MD.TY[x][j] for x in range(3)) for j in range(3)]
    za = [sum(p[x] * lift.MD.TZ[x][j] for x in range(3)) for j in range(3)]
    alpha, beta, a = lift.MD.ALPHA, lift.MD.ABAR, lift.MD.AVEC
    value = (lift.A(alpha) * lift.H(ya) + lift.A(beta) * lift.H(za)
             + lift.A(lift.T12_CONST - sum(a[x] * p[x] for x in range(3))))
    gradient = []
    for x in range(3):
        dy = sum(lift.A(lift.MD.TY[x][j]) * (1 + lift.ln(ya[j])) for j in range(3))
        dz = sum(lift.A(lift.MD.TZ[x][j]) * (1 + lift.ln(za[j])) for j in range(3))
        gradient.append(-lift.A(alpha) * dy - lift.A(beta) * dz - lift.A(a[x]))
    return value, gradient


WITNESS_EXPONENT = 56126
WITNESS_DELTA = [
    Fraction(7472857476482888965402, 10**27),
    Fraction(652316603884964407521, 10**27),
]


def main():
    value, gradient = dual_at_reference()
    p = lift.MD.PSTAR
    selector_pairs = list(product((None, 0, 1), repeat=2))
    terms = [[output_terms(channel, s, private) for s in selector_pairs]
             for channel, private in [(lift.MD.TY, 2), (lift.MD.TZ, 3)]]
    base = lift.two_letter_values()
    assert all(diff.contains(0) for diff in
               (terms[0][0][0] - base["IWY"], terms[1][0][0] - base["IWZ"],
                terms[0][0][0] + terms[0][0][1] + terms[1][0][1] - base["C"] - base["LY"],
                terms[1][0][0] + terms[0][0][1] + terms[1][0][1] - base["C"] - base["LZ"]))
    exponents = map(int, sys.argv[1:]) if len(sys.argv) > 1 else [56125, WITNESS_EXPONENT, 165876]
    for exponent in exponents:
        log_labels = lift.A(exponent) * lift.ln(2)
        shape_slopes = [log_labels + lift.ln((1 - p[i]) / p[i]) for i in range(2)]
        assert all(slope > 0 for slope in shape_slopes)
        if exponent == WITNESS_EXPONENT:
            delta = [lift.A(d) for d in WITNESS_DELTA]
            lam = lift.A(1 - sum(WITNESS_DELTA))
        else:
            ratios = [(gradient[2] - gradient[i]) / shape_slopes[i] for i in range(2)]
            assert all(ratio > 0 for ratio in ratios)
            lam = 1 / (1 + sum(ratios))
            delta = [lam * ratio for ratio in ratios]
        weight = {None: lam, 0: delta[0], 1: delta[1]}
        w2 = [weight[s] * weight[t] for s, t in selector_pairs]
        common = [sum(w * term[0] for w, term in zip(w2, receiver)) for receiver in terms]
        private = sum(w * term[1] for receiver in terms for w, term in zip(w2, receiver))
        upper_without_labels = lam * value + sum(delta[i] * lift.h2(p[i]) for i in range(2))
        slope = [lam * g for g in gradient]
        for i in range(2):
            slope[i] += delta[i] * shape_slopes[i]
        # Concavity bounds the maximum on the simplex by the reference value
        # plus max_x <slope, e_x - p>. Checking exact ball endpoints is safe.
        eps = max((g - sum(lift.A(pi) * gi for pi, gi in zip(p, slope))).upper()
                  for g in slope)
        gap = min((c + private - base["C"] - 2 * (upper_without_labels + eps)).lower()
                  for c in common)
        credit = 2 * log_labels * sum(delta[i] * lift.A(p[i]) for i in range(2))
        two_letter = min((c + private - base["C"] + credit).lower() for c in common)
        crude = (lam**2 * base["Mstar_lo"] - (1 - lam**2) * base["C"]
                 - 2 * (upper_without_labels + eps))
        if exponent == WITNESS_EXPONENT:
            assert gap > lift.A(Fraction(9, 10**12))
            assert crude < 0
            assert eps < lift.A(Fraction(1, 10**21))
        print(f"m={exponent}: exact-selector gap >= {lift.s(gap, 16)}, "
              f"eq. (52) gap bound {lift.s(crude, 16)}, "
              f"two-letter value >= {lift.s(two_letter, 16)}")


if __name__ == "__main__":
    main()
