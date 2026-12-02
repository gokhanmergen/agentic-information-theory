"""Interval certificate for the NXY clean-Z converse, in bits.

Run with Python and mpmath 1.4.1. All boxes have exact dyadic endpoints.
"""
from fractions import Fraction as F
from functools import lru_cache

from mpmath import iv

iv.dps = 30
ZERO, ONE = F(0), F(1)
HALF = F(1, 2)


def point(value):
    return iv.mpf(value.numerator) / value.denominator


def span(left, right):
    return iv.mpf([point(left).a, point(right).b])


@lru_cache(maxsize=16384)
def entropy(value):
    if value in (0, 1):
        return iv.mpf(0)
    x = point(value)
    return -(x * iv.log(x) + (1 - x) * iv.log(1 - x)) / iv.log(2)


def entropy_range(left, right):
    h_left, h_right = entropy(left), entropy(right)
    lower = min(h_left.a, h_right.a)
    upper = iv.mpf(1) if left <= HALF <= right else max(h_left.b, h_right.b)
    return iv.mpf([lower, upper])


@lru_cache(maxsize=4096)
def section_contraction_upper(q):
    if q == 0:
        return iv.mpf(0)
    if q == 1:
        return iv.mpf('0.5')
    return (iv.log(point((1 + q) / 2)) / iv.log(point(q))).b


def mixed_upper(box, weight, theta, eta_upper):
    p0, p1, q0, q1 = box
    p, q = span(p0, p1), span(q0, q1)
    h_state = entropy_range(q0, q1)
    h_y_first = entropy_range((1 + q0) / 2, (1 + q1) / 2)
    h_y = entropy_range(q0 + p0 * (1 - q0) / 2, q1 + p1 * (1 - q1) / 2)
    j = h_y - p * h_y_first - (1 - p) * h_state
    g = (1 - q) * (entropy_range(p0 / 2, p1 / 2) - p)
    state_weight = max(iv.mpf(1), (weight * theta * eta_upper).b)
    return (weight * (theta * j + (1 - theta) * g) + state_weight * h_state).b


def certify(weight, theta, target, eta_min=None):
    weight, theta, target = point(weight), point(theta), point(target).a
    threshold = None if eta_min is None else point(eta_min).a
    stack = [(ZERO, ONE, ZERO, ONE, 0)]
    accepted = discarded = 0
    while stack:
        p0, p1, q0, q1, depth = stack.pop()
        eta_upper = (1 - point(p0) * (1 - section_contraction_upper(q1))).b
        if threshold is not None and eta_upper < threshold:
            discarded += 1
            continue
        if mixed_upper((p0, p1, q0, q1), weight, theta, eta_upper) < target:
            accepted += 1
            continue
        if depth >= 40:
            raise ArithmeticError(f"Unresolved box {(p0, p1, q0, q1)}")
        if p1 - p0 >= q1 - q0:
            mid = (p0 + p1) / 2
            stack.extend([(p0, mid, q0, q1, depth + 1),
                          (mid, p1, q0, q1, depth + 1)])
        else:
            mid = (q0 + q1) / 2
            stack.extend([(p0, p1, q0, mid, depth + 1),
                          (p0, p1, mid, q1, depth + 1)])
    print(f"Upper bound {target}; {accepted} accepted, {discarded} discarded boxes", flush=True)


def reference(weight):
    p, q = HALF, F(15, 32)
    j = (entropy(q + p * (1 - q) / 2)
         - point(p) * entropy((1 + q) / 2) - point(1 - p) * entropy(q))
    return point(weight) * j + entropy(q)


if __name__ == '__main__':
    for weight, target in [(F(1), F(21, 20)), (F(7, 6), F(1059, 1000))]:
        lower = reference(weight).a
        if not point(target).b < lower:
            raise ArithmeticError("The reference point does not exceed the target")
        print(f"Weight {weight}; reference lower bound {lower}", flush=True)
        certify(weight, F(9, 10), target, F(6, 7))
    print("Weight 2, unrestricted", flush=True)
    certify(F(2), F(7, 12), F(121, 100))
