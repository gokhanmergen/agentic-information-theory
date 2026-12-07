"""Exact scalar bounds and finite checks for the quartic FEI attempt."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random

from cubic_sharp import components, entropy_interval, log2_interval, subcube_indices, walsh


P = Fraction(1, 8)
MEDIUM = Fraction(3, 16)
HIGH = Fraction(7, 32)
BLEND = Fraction(1, 10)
C = Fraction(1961, 500)


def binary_entropy_interval(p):
    return entropy_interval(p, 1 - p)


def verify_constants():
    a_lo, a_hi = binary_entropy_interval(P)
    b_lo, b_hi = entropy_interval(Fraction(13, 16), *[Fraction(1, 16)] * 3)
    _, cond_one = binary_entropy_interval(Fraction(1, 3))
    _, cond_zero = binary_entropy_interval(Fraction(1, 13))
    c_hi = MEDIUM * cond_one + (1 - MEDIUM) * cond_zero
    _, h_medium = binary_entropy_interval(MEDIUM)
    _, h_high = binary_entropy_interval(HIGH)
    # b - a is the entropy of a child conditional on its parent in the tree.
    assert b_hi < 2 * a_lo
    charges = (
        h_medium / MEDIUM,
        (h_high + BLEND) / HIGH,
        (2 * b_hi - a_lo) / (3 * P),
        c_hi / P,
        (b_hi - a_lo + c_hi) / (2 * P),
        (1 - BLEND) * a_hi / P,
        ((1 - BLEND) * b_hi + BLEND / 2) / (2 * P),
    )
    assert max(charges) < C
    mono_lo, mono_hi = entropy_interval(Fraction(49, 64), *[Fraction(1, 64)] * 15)
    assert Fraction(3402, 1000) < 2 * mono_lo <= 2 * mono_hi < Fraction(3403, 1000)
    assert Fraction(4348, 1000) < a_lo / P <= a_hi / P < Fraction(4349, 1000)
    return len(charges) + 3


def truth_from_anf(n, terms):
    return [sum(x & m == m for m in terms) % 2 for x in range(1 << n)]


def pair_diff(truth, i, j):
    return any(truth[x] ^ truth[x ^ i] ^ truth[x ^ j] ^ truth[x ^ i ^ j]
               for x in range(len(truth)) if not x & (i | j))


@lru_cache(maxsize=None)
def spectrum_entropy_upper(histogram, denominator):
    total = Fraction(0)
    for weight, count in histogram:
        probability = Fraction(weight, denominator)
        total += count * probability * log2_interval(1 / probability)[1]
    return total


def verify_quartic(truth, n, cases):
    size = len(truth)
    den = size**2
    weights = [w**2 for w in walsh(truth)]
    assert sum(weights) == den
    bits = [1 << j for j in range(n)]
    influences = {
        i: Fraction(sum(value != truth[x ^ i] for x, value in enumerate(truth)), size)
        for i in bits
    }
    lows = {i for i, p in influences.items() if p == P}
    mediums = {i for i, p in influences.items() if p == MEDIUM}
    highs = {i for i, p in influences.items() if p >= HIGH}
    assert all(p == 0 or i in lows | mediums | highs for i, p in influences.items())
    edges = {i: {j for j in bits if j != i and pair_diff(truth, i, j)}
             for i in lows}
    for i, neighbors in edges.items():
        for j in neighbors:
            assert sum(w for s, w in enumerate(weights) if s & i and s & j) == den * P / 2
    for block in components(lows, edges):
        if len(block) >= 3:
            cases.add("large")
        elif any(edges[i] & mediums for i in block):
            cases.add((len(block), "medium"))
        else:
            cases.add((len(block), "no medium"))
            if len(block) == 2:
                active = 0
                local_inputs = subcube_indices(i.bit_length() - 1 for i in block)
                for y in subcube_indices(j.bit_length() - 1 for j in highs):
                    weight = sum(truth[x | y] for x in local_inputs)
                    assert weight in (0, 1, 3, 4)
                    active += weight in (1, 3)
                assert 4 * active == 2**len(highs)
    hist = tuple(sorted(Counter(w for w in weights if w).items()))
    assert spectrum_entropy_upper(hist, den) <= C * sum(influences.values())


def verify_minimum_blocks():
    rng = Random(20261206)
    checked = 0
    for d in range(3, 8):
        for _ in range(24):
            points = [rng.randrange(1 << d) for _ in range(2)]
            columns = [[1 << j for j in range(d)] +
                       [rng.randrange(1, 1 << d) for _ in range(2)] for _ in points]
            size = 1 << (d + 2)

            def is_point(x, block):
                image = 0
                for j, column in enumerate(columns[block]):
                    if x & (1 << j):
                        image ^= column
                return image == points[block]

            signs = [[is_point(x, block) for x in range(size)] for block in range(2)]
            influence = Fraction(1, 1 << (d - 1))
            for truth in signs:
                for j in range(d + 2):
                    assert sum(a != truth[x ^ (1 << j)] for x, a in enumerate(truth)) == size * influence
                weights = Counter(w**2 for w in walsh(truth) if w)
                unit = (size * influence)**2
                assert weights == {(size * (1 - influence))**2: 1, unit: 2**d - 1}
            checked += len(signs)
    return checked


def main():
    checked = verify_constants()
    cases = set()
    for table in range(1 << 16):
        verify_quartic([(table >> x) & 1 for x in range(16)], 4, cases)
    exhaustive = 1 << 16
    rng = Random(20261206)
    sampled = 0
    for n in range(5, 9):
        allowed = [sum(1 << j for j in indices) for d in range(1, 5)
                   for indices in combinations(range(n), d)]
        for _ in range(80):
            terms = rng.sample(allowed, rng.randint(1, len(allowed)))
            verify_quartic(truth_from_anf(n, terms), n, cases)
            sampled += 1
    explicit = [(6, [15, 51]), (7, [15, 51, 68]), (4, [15, 4, 8]),
                (4, [15, 2, 4, 8])]
    for n, terms in explicit:
        verify_quartic(truth_from_anf(n, terms), n, cases)
    assert cases == {"large", (1, "medium"), (2, "medium"),
                     (1, "no medium"), (2, "no medium")}
    affine = verify_minimum_blocks()
    print(f"{checked} exact scalar comparisons, {exhaustive} exhaustive truth tables, "
          f"{sampled + len(explicit)} larger or targeted quartics, "
          f"and {affine} affine point blocks passed")


if __name__ == "__main__":
    main()
