"""Exact scalar and finite checks for the sharp cubic FEI inequality."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, floor
from random import Random


def unit_log_interval(x):
    """Bound ln(x) when 1 <= x <= 2 by the positive atanh series."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    partial = 2 * sum(z**(2 * j + 1) / (2 * j + 1) for j in range(18))
    return partial, partial + 2 * z**37 / (37 * (1 - z*z))


@lru_cache(maxsize=None)
def log2_interval(x):
    x = Fraction(x)
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    lo, hi = unit_log_interval(x)
    lo2, hi2 = unit_log_interval(Fraction(2))
    return shift + lo/hi2, shift + hi/lo2


def entropy_interval(*weights):
    intervals = [(weight, log2_interval(1 / weight)) for weight in weights]
    return tuple(sum(weight * interval[i] for weight, interval in intervals)
                 for i in range(2))


def verify_constants():
    monomial_lo, _ = entropy_interval(Fraction(9, 16), *[Fraction(1, 16)] * 7)
    a_lo = monomial_lo / 3
    blend = Fraction(3, 20)
    low_gap = Fraction(1, 200)
    _, h_quarter = entropy_interval(Fraction(1, 4), Fraction(3, 4))
    _, h_pair = entropy_interval(Fraction(5, 8), *[Fraction(1, 8)] * 3)
    _, h_high = entropy_interval(Fraction(3, 8), Fraction(5, 8))
    assert (1 - blend) * h_quarter < a_lo - low_gap
    assert ((1 - blend) * h_pair + blend) / 2 < a_lo - low_gap
    assert ((1 - blend) * (1 + log2_interval(7)[1]/2) + blend) / 3 < a_lo - low_gap
    assert Fraction(1, 2) + (1 - blend)/4 < a_lo - low_gap
    assert a_lo / 4 > low_gap
    assert (h_high + blend) / Fraction(3, 8) < 4 * a_lo - Fraction(1, 100)
    return 4 * a_lo


def walsh(truth):
    values = [1 - 2 * bit for bit in truth]
    half = 1
    while half < len(values):
        for first in range(0, len(values), 2 * half):
            for index in range(first, first + half):
                a, b = values[index], values[index + half]
                values[index], values[index + half] = a + b, a - b
        half *= 2
    return values


def components(vertices, edges):
    remaining = set(vertices)
    result = []
    while remaining:
        component = {remaining.pop()}
        frontier = list(component)
        while frontier:
            for neighbor in edges[frontier.pop()] & remaining:
                remaining.remove(neighbor)
                component.add(neighbor)
                frontier.append(neighbor)
        result.append(component)
    return result


def equality_blocks(n, monomials, truth):
    """Recognize disjoint point indicators from their truth tables."""
    edges = [set() for _ in range(n)]
    active = set()
    for monomial in monomials:
        support = {i for i in range(n) if monomial & (1 << i)}
        active |= support
        for i in support:
            edges[i].update(support - {i})
    blocks = components(active, edges)
    for block in blocks:
        if len(block) != 3:
            return None
        indices = subcube_indices(block)
        if sum(truth[index] for index in indices) not in {1, 7}:
            return None
    return len(blocks)


def subcube_indices(coordinates):
    indices = [0]
    for i in sorted(coordinates):
        indices += [x | (1 << i) for x in indices]
    return indices


def has_internal_cubic(block, monomials):
    return any(sum(1 << i for i in triple) in monomials
               for triple in combinations(block, 3))


def verify_component_laws(truth, monomials, blocks, high):
    for block in blocks:
        indices = subcube_indices(block)
        laws = [
            tuple(w**2 for w in walsh([truth[x | y] for x in indices]))
            for y in subcube_indices(high)
        ]
        if has_internal_cubic(block, monomials):
            unit = len(indices)**2 // 16
            assert len(set(laws)) == 1 and laws[0][0] == 9 * unit
            assert Counter(w for w in laws[0] if w) == {9 * unit: 1, unit: 7}
        elif len(block) == 1:
            assert all(sum(w > 0 for w in law) == 1 for law in laws)
        else:
            active = [law for law in laws if law[0] != len(indices)**2]
            assert 2 * len(active) == len(laws)
            for law in active:
                support = [w for w in law if w]
                assert len(support) >= 4 and len(set(support)) == 1
                if len(block) <= 3:
                    assert len(support) == 4


SCALE = 10**12


@lru_cache(maxsize=None)
def entropy_numerator_upper(weight, denominator):
    """Bound SCALE * denominator times the entropy contribution."""
    return ceil(SCALE * weight * log2_interval(Fraction(denominator, weight))[1])


def verify(n, monomials, truth, constant_lower):
    size = 1 << n
    denominator = size**2
    weights = [value**2 for value in walsh(truth)]
    assert sum(weights) == denominator

    # Measure influences in the input domain, independently of the transform.
    derivatives = [
        sum(truth[x] ^ truth[x ^ (1 << i)] for x in range(size))
        for i in range(n)
    ]
    influence_numerator = size * sum(derivatives)
    assert influence_numerator == sum(s.bit_count() * w for s, w in enumerate(weights))

    high = {i for i, value in enumerate(derivatives) if 8 * value >= 3 * size}
    high_numerator = size * sum(derivatives[i] for i in high)
    low = {i for i, value in enumerate(derivatives) if 4 * value == size}
    assert all(value == 0 or i in low or 8 * value >= 3 * size
               for i, value in enumerate(derivatives))
    low_edges = [set() for _ in range(n)]
    for monomial in monomials:
        support = {i for i in low if monomial & (1 << i)}
        for i in support:
            low_edges[i].update(support - {i})
    low_blocks = components(low, low_edges)
    exceptional = sum(
        len(block) for block in low_blocks
        if len(block) != 3 or not has_internal_cubic(block, monomials)
    )
    verify_component_laws(truth, monomials, low_blocks, high)

    block_count = equality_blocks(n, monomials, truth)
    if block_count is not None:
        assert exceptional == 0 and high_numerator == 0
        assert 4 * influence_numerator == 3 * block_count * denominator
        # Verify the exact tensor-product spectrum, up to a permutation.
        expected = Counter({
            denominator * 9**k // 16**block_count:
                comb(block_count, k) * 7**(block_count - k)
            for k in range(block_count + 1)
        })
        assert Counter(w for w in weights if w) == expected
    else:
        lhs = sum(entropy_numerator_upper(w, denominator) for w in weights if w)
        rhs = constant_lower * influence_numerator
        rhs -= SCALE * Fraction(exceptional * denominator, 200)
        rhs -= SCALE * Fraction(high_numerator, 100)
        assert lhs <= floor(rhs)
    return block_count


def value_table(n, monomials):
    return [sum(x & monomial == monomial for monomial in monomials) % 2
            for x in range(1 << n)]


def monomial_masks(n):
    return [s for s in range(1 << n) if s.bit_count() <= 3]


def verify_cubics(constant_lower):
    total = 0
    equalities = 0
    for n in range(5):
        masks = monomial_masks(n)
        for code in range(1 << len(masks)):
            monomials = {s for i, s in enumerate(masks) if code & (1 << i)}
            blocks = verify(n, monomials, value_table(n, monomials), constant_lower)
            equalities += int(blocks is not None)
            total += 1

    # All constants and all one-block cases through n=4.
    assert equalities == 10 + 2 * 8 * (1 + 4)

    rng = Random(20261204)
    for n in range(5, 10):
        masks = monomial_masks(n)
        for _ in range(100):
            monomials = {s for s in masks if rng.randrange(5) == 0}
            verify(n, monomials, value_table(n, monomials), constant_lower)
            total += 1

    # Low-influence path components with a common high-influence switch.
    # The extra disjoint edge makes the switch itself high-influence.
    for path_size in range(2, 9):
        switch = 1 << (path_size + 2)
        monomials = {switch | (3 << i) for i in range(path_size - 1)}
        monomials.add(switch | (3 << path_size))
        n = path_size + 3
        assert verify(n, monomials, value_table(n, monomials), constant_lower) is None
        total += 1

    # Isolated low-influence bit 0 and two pairs, with high bits 1 and 2.
    monomials = {7, 26, 100}
    assert verify(7, monomials, value_table(7, monomials), constant_lower) is None
    total += 1

    # Affine pullbacks of a cubic point indicator and disjoint products.
    for n in range(3, 10):
        monomials = {(1 << i) | 6 for i in range(n) if i not in {1, 2}}
        assert verify(n, monomials, value_table(n, monomials), constant_lower) == (
            1 if n == 3 else None
        )
        total += 1
    for count in range(1, 4):
        n = 3 * count
        monomials = {7 << (3 * index) for index in range(count)}
        assert verify(n, monomials, value_table(n, monomials), constant_lower) == count
        total += 1
    return total


if __name__ == "__main__":
    lower = floor(SCALE * verify_constants())
    print(f"Scalar bounds and {verify_cubics(lower):,} exact finite checks passed.")
