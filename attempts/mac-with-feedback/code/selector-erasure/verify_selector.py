#!/usr/bin/env python3
"""Certify two-use support improvements and the operational genie bound."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from mpmath import iv, mp


mp.dps = iv.dps = 60
UNIT = iv.mpf(1)
LN2 = iv.log(2)


def rational(value):
    """Enclose an exact integer or Fraction."""
    value = Fraction(value)
    return iv.mpf(value.numerator) / value.denominator


def lower(interval):
    return mp.make_mpf(interval._mpi_[0])


def upper(interval):
    return mp.make_mpf(interval._mpi_[1])


def entropy(probabilities):
    return -sum(
        p * iv.log(p) / LN2
        for p in map(rational, probabilities)
        if lower(p) > 0
    )


def binary_entropy(value):
    return entropy([value, 1 - value])


def h_tangent(point, value):
    """Enclose h(point) + h'(point) (value - point)."""
    p = rational(point)
    return binary_entropy(point) + iv.log((UNIT - p) / p) / LN2 * rational(value - point)


def g_tangent(point, value):
    return h_tangent(point / 2, value / 2) - rational(value)


def certify_rectangle(coefficients, threshold):
    """Bound a nonnegative combination of d, h(a), I1 and I2 on [0,1]^2.

    Replace each one-variable concave function by its midpoint tangent.
    The resulting bilinear upper bound attains its maximum at a corner.
    """
    d_weight, entropy_weight, first_weight, second_weight = map(rational, coefficients)
    zero, one = Fraction(0), Fraction(1)
    stack = [(zero, one, zero, one)]
    checked = 0
    largest_terminal_upper = mp.mpf(0)
    while stack:
        a0, a1, b0, b1 = stack.pop()
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        checked += 1
        assert checked < 100_000, "rectangle certificate did not close"
        corners = []
        for a, b in product((a0, a1), (b0, b1)):
            bound = d_weight * rational(1 - a - b + 2 * a * b)
            if upper(entropy_weight) > 0:
                bound += entropy_weight * h_tangent(am, a)
            if upper(first_weight) > 0:
                bound += first_weight * (
                    rational(1 - b) * g_tangent(am, a)
                    + rational(b) * g_tangent(1 - am, 1 - a)
                )
            if upper(second_weight) > 0:
                bound += second_weight * (
                    rational(1 - a) * g_tangent(bm, b)
                    + rational(a) * g_tangent(1 - bm, 1 - b)
                )
            corners.append(upper(bound))
        bound = max(corners)
        if bound < threshold:
            largest_terminal_upper = max(largest_terminal_upper, bound)
        elif a1 - a0 >= b1 - b0:
            stack.extend([(a0, am, b0, b1), (am, a1, b0, b1)])
        else:
            stack.extend([(a0, a1, b0, bm), (a0, a1, bm, b1)])
    return largest_terminal_upper, checked


def channel(first, second, output):
    return Fraction(first + second if output else 2 - first - second, 2)


def two_use_channel():
    """Order a strategy as (first input, reply to 0, reply to 1)."""
    strategies = list(product(range(2), repeat=3))
    outputs = list(product(range(2), repeat=2))
    return [
        [
            [
                channel(s[0], t[0], y0) * channel(s[1 + y0], t[1 + y0], y1)
                for y0, y1 in outputs
            ]
            for t in strategies
        ]
        for s in strategies
    ]


def probability_row(numerators, denominator, length):
    assert len(numerators) == length
    assert all(isinstance(n, int) and n >= 0 for n in numerators)
    assert sum(numerators) == denominator
    return [Fraction(n, denominator) for n in numerators]


def witness_pair(record, denominator, table, table_entropies):
    aux = probability_row(record["aux"], denominator, 4)
    first = [probability_row(row, denominator, 8) for row in record["first"]]
    second = [probability_row(row, denominator, 8) for row in record["second"]]
    assert len(first) == len(second) == len(aux)
    channel_entropy, first_conditional_entropy, second_conditional_entropy = (iv.mpf(0) for _ in range(3))
    marginal = [Fraction(0)] * 4
    for w, p, q in zip(aux, first, second):
        if w == 0:
            continue
        for a, b in product(range(8), repeat=2):
            weight = w * p[a] * q[b]
            if weight:
                channel_entropy += rational(weight) * table_entropies[a][b]
                for y, value in enumerate(table[a][b]):
                    marginal[y] += weight * value
        for b in range(8):
            if q[b]:
                row = [sum(p[a] * table[a][b][y] for a in range(8)) for y in range(4)]
                first_conditional_entropy += rational(w * q[b]) * entropy(row)
        for a in range(8):
            if p[a]:
                row = [sum(q[b] * table[a][b][y] for b in range(8)) for y in range(4)]
                second_conditional_entropy += rational(w * p[a]) * entropy(row)
    private = (first_conditional_entropy + second_conditional_entropy - 2 * channel_entropy) / 2
    joint = (entropy(marginal) - channel_entropy) / 2
    return private, joint


def line(point, weight):
    private, joint = point
    return private * rational(1 - weight) + joint * rational(weight)


def main():
    data = json.loads(Path(__file__).with_name("two_use_witnesses.json").read_text())
    denominator = data["denominator"]
    assert isinstance(denominator, int) and denominator > 0
    step = data["interval_denominator"]
    assert step == 50 and len(data["witnesses"]) == 30
    table = two_use_channel()
    assert all(sum(row) == 1 for rows in table for row in rows)
    table_entropies = [[entropy(row) for row in rows] for rows in table]
    witnesses = [witness_pair(row, denominator, table, table_entropies) for row in data["witnesses"]]

    total_boxes = 0
    smallest_margin = mp.mpf(1)
    for i in range(len(witnesses) + 1):
        theta = Fraction(i, step)
        adjacent = witnesses[max(0, i - 1):i + 1]
        margin = rational(Fraction(1, 2000))
        target = min(lower(line(witness, theta) - margin) for witness in adjacent)
        bound, checked = certify_rectangle((theta, 0, 1 - theta, 1 - theta), target)
        for witness in adjacent:
            difference = line(witness, theta) - iv.mpf(bound)
            assert lower(difference) > upper(margin)
            smallest_margin = min(smallest_margin, lower(difference))
        total_boxes += checked
    print(f"g2 > g1 + 1/2000 on [0,3/5]; {total_boxes} rectangles, margin >= {mp.nstr(smallest_margin, 8)}")

    weights = [Fraction(n, 100_000) for n in (1954, 75199, 22847)]
    assert sum(weights) == 1
    bound, checked = certify_rectangle(
        (weights[2] / 2, weights[0], 0, weights[1]),
        lower(rational(Fraction(316, 1000))),
    )
    assert bound < lower(rational(Fraction(316, 1000)))
    print(f"operational sum < 632/1000; {checked} rectangles")

    a = Fraction(8, 100)
    private = 2 * (
        rational(1 - a) * (binary_entropy(a / 2) - rational(a))
        + rational(a) * (binary_entropy((1 - a) / 2) - rational(1 - a))
    )
    joint = rational(1 - 2 * a + 2 * a * a)
    assert lower(joint - private) > 0
    assert lower(line((private, joint), Fraction(3, 5))) > upper(rational(Fraction(635, 1000)))
    print("g1 > 635/1000 on [3/5,1]")


if __name__ == "__main__":
    main()
