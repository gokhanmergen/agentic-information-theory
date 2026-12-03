"""Exact MAP success and concatenation bounds for fair-deletion traces."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod


@cache
def law(word, samples):
    single = Counter()
    for mask in product((0, 1), repeat=len(word)):
        single[tuple(bit for bit, keep in zip(word, mask) if keep)] += 1
    return {traces: prod(single[trace] for trace in traces)
            for traces in product(single, repeat=samples)}


def words(length):
    return list(product((0, 1), repeat=length))


def best(length, samples):
    most_likely = {}
    for word in words(length):
        for trace, mass in law(word, samples).items():
            most_likely[trace] = max(mass, most_likely.get(trace, 0))
    by_lengths = Counter()
    for traces, mass in most_likely.items():
        by_lengths[tuple(map(len, traces))] += mass
    denominator = 2 ** (length * (samples + 1))
    return (Fraction(sum(by_lengths.values()), denominator),
            Fraction(max(by_lengths.values()), denominator))


def overlap(a, b, samples):
    p, q = law(a, samples), law(b, samples)
    return Fraction(sum(min(mass, q.get(trace, 0)) for trace, mass in p.items()),
                    2 ** (len(a) * samples))


for samples in range(1, 4):
    optimum, fixed_lengths = zip(*(best(n, samples) for n in range(7)))
    for n in range(7):
        assert fixed_lengths[n] <= optimum[n] <= (n + 1) ** samples * fixed_lengths[n]
    for left in range(1, 7):
        for right in range(1, 7 - left):
            segmented = optimum[left] * optimum[right]
            assert segmented / (min(left, right) + 1) ** samples <= optimum[left + right]
            assert optimum[left + right] <= segmented
            assert fixed_lengths[left + right] >= fixed_lengths[left] * fixed_lengths[right]
    for m in range(1, 4):
        for k in range(1, 6 // m + 1):
            assert optimum[k*m] <= optimum[m] ** k
            for a, b in combinations(words(m), 2):
                shared = overlap(a, b, samples)
                assert 1 - shared <= samples * (1 - overlap(a, b, 1))
                assert optimum[k*m] <= (1 - shared / 2**m) ** k
    print(samples, 'A:', ', '.join(map(str, optimum[1:])), flush=True)
    print(samples, 'B:', ', '.join(map(str, fixed_lengths[1:])), flush=True)
