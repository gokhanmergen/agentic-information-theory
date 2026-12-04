"""Exact finite checks for the fix-free code construction with interval seeds."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product


def children(node):
    lengths, index, start = node
    for shorter in range(index):
        yield lengths, shorter, start
        yield lengths, shorter, start + lengths[index] - lengths[shorter]


def closure(nodes):
    pending = list(nodes)
    seen = set(pending)
    while pending:
        for child in children(pending.pop()):
            if child not in seen:
                seen.add(child)
                pending.append(child)
    return seen


@cache
def availability_histogram(lengths):
    root_children = list(children((lengths, len(lengths) - 1, 0)))
    nodes = sorted(closure(root_children))
    node_bits = {node: 1 << index for index, node in enumerate(nodes)}
    layer_masks = [0] * (len(lengths) - 1)
    decisions = []
    for node in nodes:
        bit = node_bits[node]
        layer_masks[node[1]] |= bit
        decisions.append((bit, sum(node_bits[child] for child in children(node))))
    proper_affixes = sum(node_bits[node] for node in root_children)
    histogram = Counter()
    for seeds in range(1 << len(nodes)):
        selected = 0
        for bit, affixes in decisions:
            if seeds & bit and not selected & affixes:
                selected |= bit
        if not selected & proper_affixes:
            counts = tuple((mask & seeds).bit_count() for mask in layer_masks)
            histogram[counts] += 1
    return tuple(mask.bit_count() for mask in layer_masks), histogram


def availability(lengths, probabilities):
    sizes, histogram = availability_histogram(lengths)
    weights = []
    denominator = 1
    for size, probability in zip(sizes, probabilities, strict=True):
        yes = probability.numerator
        no = probability.denominator - yes
        weights.append([yes**count * no**(size - count) for count in range(size + 1)])
        denominator *= probability.denominator**size
    numerator = 0
    for counts, multiplicity in histogram.items():
        term = multiplicity
        for layer, count in enumerate(counts):
            term *= weights[layer][count]
        numerator += term
    return Fraction(numerator, denominator)


def check_availability():
    probabilities = tuple(map(Fraction, ("0", "1/5", "1/2", "4/5", "1")))
    cases = 0
    for a, b, c in product(range(1, 5), repeat=3):
        lengths = (5, 5 + a, 5 + a + b, 5 + a + b + c)
        for u, v, w in product(probabilities, repeat=3):
            d2 = v * (1 - u)**2
            p_two = u + d2
            avail_three = availability(lengths[:3], (u, v))
            assert avail_three >= (1 - p_two)**2
            if a != b:
                assert avail_three == (1 - p_two)**2
            p = p_two + w * avail_three
            avail_four = availability(lengths, (u, v, w))
            covariance = avail_four - (1 - p)**2
            if b != c or a == b == c:
                assert covariance >= 0
            else:
                if a == 2 * b:
                    h0 = (1 - u) * (1 - v)
                    h1 = 1 - u
                    second_moment = (1 - u) * h0**2 + u * h1**2
                    variance = second_moment - (1 - p_two)**2
                else:
                    second_moment = (1 - p_two)**2
                    variance = 0
                expected = second_moment * w**2 * d2 * (1 - 2 * u - d2)
                expected += variance * (1 - w + w * (u + d2))**2
                assert covariance == expected
            if p <= Fraction(7, 8):
                assert covariance >= -Fraction(49, 64) * (p - Fraction(1, 2))**2
                assert avail_four >= Fraction(3, 4) - p + (p - Fraction(1, 2))**2 / 5
            cases += 1

    lengths = (5, 6, 9, 12)
    half = Fraction(1, 2)
    p = half + Fraction(1, 8) + half * availability(lengths[:3], (half, half))
    assert p == Fraction(89, 128)
    assert availability(lengths, (half, half, half)) - (1 - p)**2 == -Fraction(9, 16384)
    return cases


def check_signed_gaps():
    cases = 0
    for depth in range(2, 8):
        for gaps in product(range(1, 4), repeat=depth - 1):
            lengths = tuple(accumulate(gaps, initial=5))
            root = (lengths, depth - 1, 0)
            proper = list(children(root))
            left = closure(proper[::2])
            right = closure(proper[1::2])
            signed_sums = {0}
            for gap in gaps[:-1]:
                signed_sums = {value + sign * gap for value in signed_sums for sign in (-1, 0, 1)}
            assert bool(left & right) == (gaps[-1] in signed_sums)
            assert len(left | right) + 1 <= 2**depth - 1
            cases += 1
    return cases


def check_collisions():
    cases = 0
    for alphabet_size, length, shift in product((2, 3), range(1, 5), range(1, 6)):
        collisions = sum(
            word[:length] == word[shift : shift + length]
            for word in product(range(alphabet_size), repeat=length + shift)
        )
        assert collisions == alphabet_size**shift
        cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_availability()} exact availability and covariance cases")
    print(f"{check_signed_gaps()} exact signed-gap and node-count cases")
    print(f"{check_collisions()} exact word-collision cases")
