"""Check the proposed information radius of the three-sample waveform channel.

Uses exact rational Bernstein coefficients and mpmath's interval logarithm.
Run with Python 3, NumPy and mpmath. All decisions to accept a box use
rational or outward-rounded interval inequalities.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb

import numpy as np
from mpmath import iv

iv.dps = 35
BITS = 3
SLOTS = frozenset(range(BITS))
SUBSETS = [tuple(frozenset(s) for s in combinations(SLOTS, i)) for i in range(4)]
B = F(3, 16)
R_LOW = F(1, 125)
R = iv.mpf(8192) / (iv.mpf(3)**12 * iv.sqrt(3))
REFERENCE = (iv.mpf(1), iv.mpf(3)/16, R, iv.mpf(3)/16,
             iv.mpf(3)/16, R, iv.mpf(3)/16, iv.mpf(1))
LOG_REFS = tuple(iv.log(r) for r in REFERENCE)


def coefficients(right):
    """Probability rows conditioned on three independent binomial counts."""
    data = np.full((4, 4, 4, 8), F(0), dtype=object)
    for i, j, k in product(range(4), repeat=3):
        weight = F(1, comb(3, i) * comb(3, j) * comb(3, k))
        for left, middle, ones in product(SUBSETS[i], SUBSETS[j], SUBSETS[k]):
            middle = middle - left
            m, h = len(middle), len(middle & ones)
            for positions in combinations(range(m), h):
                word = (0,)*i + tuple(int(q in positions) for q in range(m)) + (right,)*(3-i-m)
                index = 4 * word[0] + 2 * word[1] + word[2]
                data[i, j, k, index] += weight / comb(m, h)
    assert all(sum(row) == 1 for row in data.reshape(-1, 8))
    return data


def bisect_rows(data, axis):
    a, b, c, d = np.moveaxis(data, axis, 0)
    ab, bc, cd = (a+b)/2, (b+c)/2, (c+d)/2
    left, right = (ab+bc)/2, (bc+cd)/2
    midpoint = (left+right)/2
    return (np.moveaxis(np.stack([a, ab, left, midpoint]), 0, axis),
            np.moveaxis(np.stack([midpoint, right, cd, d]), 0, axis))


def point(x):
    return iv.mpf(x.numerator)/x.denominator


def interval(left, right):
    return iv.mpf([point(left).a, point(right).b])


@lru_cache(maxsize=65536)
def entropy_term(x):
    if x == 0 or x == 1:
        return iv.mpf(0)
    a = point(x)
    return a * iv.log(a)


def radius_le_zero(row):
    value = sum(entropy_term(x) - point(x) * log_r for x, log_r in zip(row, LOG_REFS))
    return value.b <= 0


def zero_mass(x, y, z, right):
    return x + (1-x) * y * (1-z) + (1-x) * (1-y) * (1-right)


def small_mass_or_alternation(bounds, rows, right):
    masses = [zero_mass(*corner, right) for corner in product(*bounds)]
    p0, p1 = min(masses), max(masses)
    if p1 <= F(1, 256) or p0 >= F(255, 256):
        return True
    if p0 == 0 or p1 == 1:
        return False
    for index, power in ((2, 2), (5, 1)):
        mass_lower = min(3 * p**power * (1-p)**(3-power) for p in (p0, p1))
        if max(rows[:, index]) > (R_LOW/B)*mass_lower:
            return False
    return True


def rising_to_pure(bounds, data, rows, right):
    z0, z1 = bounds[2]
    if right != 0 or z1 != 1 or z0 < F(9, 10):
        return False
    deriv = ((data[:, :, 1:, :] - data[:, :, :-1, :]) * 3 / (z1-z0)).reshape(-1, 8)
    value = iv.mpf(0)
    for i in range(8):
        v0, v1 = min(rows[:, i]), max(rows[:, i])
        d0, d1 = min(deriv[:, i]), max(deriv[:, i])
        if i == 5:
            # The vanishing probability of 101 contributes nonnegatively.
            if d1 > 0 or point(v1).b > (R/iv.exp(1)).a:
                return False
            continue
        if v0 <= 0:
            return False
        term = interval(d0, d1) * (iv.log(interval(v0, v1)) + 1 - LOG_REFS[i])
        value += term
    return value.a >= 0


def check(right):
    stack = [(0, ((F(0), F(1)),)*3, coefficients(right))]
    counts = [0, 0, 0]
    depth = 0
    while stack:
        level, bounds, data = stack.pop()
        rows = data.reshape(-1, 8)
        if small_mass_or_alternation(bounds, rows, right):
            counts[0] += 1
        elif rising_to_pure(bounds, data, rows, right):
            counts[1] += 1
        elif all(radius_le_zero(row) for row in rows):
            counts[2] += 1
        else:
            if level >= 70:
                raise ArithmeticError(f"Unresolved domain at depth {level}: {bounds}")
            axis = level % 3
            left, right_end = bounds[axis]
            center = (left + right_end)/2
            for endpoints, child in zip(((left, center), (center, right_end)), bisect_rows(data, axis)):
                box = bounds[:axis]+(endpoints,)+bounds[axis+1:]
                stack.append((level + 1, box, child))
            continue
        depth = max(depth, level)
    print(f"right={right}: entropy={counts[0]}, derivative={counts[1]}, "
          f"Bernstein={counts[2]}, depth={depth}", flush=True)


if __name__ == "__main__":
    assert R.a >= point(R_LOW).b
    assert R.b < point(B).a
    assert R.a > iv.mpf(3)/512
    for right_endpoint in (0, 1):
        check(right_endpoint)
