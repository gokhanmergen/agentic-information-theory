#!/usr/bin/env python3
"""Certify two-use support improvements and the operational genie bound."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
import json
from pathlib import Path


SCALE = 1 << 64


@dataclass(frozen=True)
class Interval:
    """Closed interval with endpoints in units of 2**-64."""

    lo: int
    hi: int

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a * b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(products) // SCALE, -(-max(products) // SCALE))


def rational(value):
    """Round a rational outward to the fixed dyadic grid."""
    numerator, denominator = Fraction(value).as_integer_ratio()
    scaled = numerator * SCALE
    return Interval(scaled // denominator, -(-scaled // denominator))


def rational_range(low, high):
    return Interval(rational(low).lo, rational(high).hi)


def sum_intervals(values):
    return sum(values, rational(0))


def log_series(value):
    """Natural-log enclosure for a rational in [1,2] using 26 terms."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    square = z * z
    term = z
    total = Fraction(0)
    for j in range(26):
        total += 2 * term / (2 * j + 1)
        term *= square
    tail = 2 * term / (53 * (1 - square))
    return total, total + tail


LN2_LO, LN2_HI = log_series(Fraction(2))


@cache
def log2(value):
    """Scale into [1,2) and divide the rational log bounds by ln 2."""
    value = Fraction(value)
    assert value > 0
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    leading = value / (1 << exponent) if exponent >= 0 else value * (1 << -exponent)
    if leading < 1:
        leading *= 2
        exponent -= 1
    low, high = log_series(leading)
    return rational_range(exponent + low / LN2_HI, exponent + high / LN2_LO)


def entropy(probabilities):
    assert all(p >= 0 for p in probabilities) and sum(probabilities) == 1
    return sum_intervals(rational(-p) * log2(p) for p in probabilities if p)


@cache
def binary_entropy(value):
    return entropy([value, 1 - value])


def h_tangent(point, value):
    """Enclose h(point) + h'(point) (value - point)."""
    return binary_entropy(point) + log2((1 - point) / point) * rational(value - point)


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
    largest_terminal_upper = 0
    while stack:
        a0, a1, b0, b1 = stack.pop()
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        checked += 1
        assert checked < 100_000, "rectangle certificate did not close"
        corners = []
        for a, b in product((a0, a1), (b0, b1)):
            bound = d_weight * rational(1 - a - b + 2 * a * b)
            if entropy_weight.hi > 0:
                bound += entropy_weight * h_tangent(am, a)
            if first_weight.hi > 0:
                bound += first_weight * (
                    rational(1 - b) * g_tangent(am, a)
                    + rational(b) * g_tangent(1 - am, 1 - a)
                )
            if second_weight.hi > 0:
                bound += second_weight * (
                    rational(1 - a) * g_tangent(bm, b)
                    + rational(a) * g_tangent(1 - bm, 1 - b)
                )
            corners.append(bound.hi)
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
    channel_entropy = rational(0)
    first_conditional_entropy = rational(0)
    second_conditional_entropy = rational(0)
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
    half = rational(Fraction(1, 2))
    private = half * (first_conditional_entropy + second_conditional_entropy) - channel_entropy
    joint = half * (entropy(marginal) - channel_entropy)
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
    smallest_margin = SCALE
    for i in range(len(witnesses) + 1):
        theta = Fraction(i, step)
        adjacent = witnesses[max(0, i - 1):i + 1]
        margin = rational(Fraction(1, 2000))
        target = min((line(witness, theta) - margin).lo for witness in adjacent)
        bound, checked = certify_rectangle((theta, 0, 1 - theta, 1 - theta), target)
        for witness in adjacent:
            difference = line(witness, theta) - Interval(bound, bound)
            assert difference.lo > margin.hi
            smallest_margin = min(smallest_margin, difference.lo)
        total_boxes += checked
    assert smallest_margin > rational(Fraction(5058, 10**7)).hi
    print(f"g2 > g1 + 1/2000 on [0,3/5]; {total_boxes} rectangles, margin > 0.0005058")

    weights = [Fraction(n, 100_000) for n in (1954, 75199, 22847)]
    assert sum(weights) == 1
    bound, checked = certify_rectangle(
        (weights[2] / 2, weights[0], 0, weights[1]),
        rational(Fraction(316, 1000)).lo,
    )
    assert bound < rational(Fraction(316, 1000)).lo
    print(f"operational sum < 632/1000; {checked} rectangles")

    a = Fraction(8, 100)
    private = rational(2) * (
        rational(1 - a) * (binary_entropy(a / 2) - rational(a))
        + rational(a) * (binary_entropy((1 - a) / 2) - rational(1 - a))
    )
    joint = rational(1 - 2 * a + 2 * a * a)
    assert (joint - private).lo > 0
    assert line((private, joint), Fraction(3, 5)).lo > rational(Fraction(635, 1000)).hi
    print("g1 > 635/1000 on [3/5,1]")


if __name__ == "__main__":
    main()
