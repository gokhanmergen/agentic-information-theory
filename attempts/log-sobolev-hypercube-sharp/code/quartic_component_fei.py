"""Rational scalar certificates and finite regressions for the quartic FEI bound."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random

from cubic_sharp import components, entropy_interval, log2_interval, subcube_indices, walsh
from quartic_fei import pair_diff, truth_from_anf


P = Q(1, 8)
BLEND = Q(169, 1000)
BOUND = Q(759, 200)
LOW_PROFILE_BOUND = Q(3753, 1000)


def binary_interval(x):
    return entropy_interval(x, 1 - x)


def mixture(odd):
    return (Q(3, 4) + (1 - odd) / 16, *((1 - odd) / 16,) * 3, *(odd / 16,) * 4)


def cross_entropy_upper(weights, reference):
    return sum(p * log2_interval(1 / q)[1] for p, q in zip(weights, reference) if p)


def probe_bound(rank, intercept, slope):
    return ((1 - P) * log2_interval(1 / intercept)[1]
            + rank * (Q(1, 4) - P / 2) * log2_interval(1 / slope)[1]
            + P / 2**rank * sum(
                comb(rank, j) * log2_interval(1 / (1 - intercept * slope**j))[1]
                for j in range(rank + 1)
            ))


def verify_scalars():
    a_lo, a_hi = binary_interval(P)
    c1 = probe_bound(1, Q(11, 12), Q(9, 11))
    c2 = probe_bound(2, Q(379, 400), Q(337, 400))
    c3 = probe_bound(3, Q(969, 1000), Q(108, 125))
    h_quarter = binary_interval(Q(1, 4))[1]
    b = entropy_interval(Q(13, 16), *[Q(1, 16)] * 3)[1]
    active_lo, active_hi = entropy_interval(Q(5, 8), *[Q(1, 8)] * 3)
    b_active = active_hi / 2
    rank_one_three = max(cross_entropy_upper(mixture(Q(u)), mixture(Q(23, 32)))
                         for u in (0, 1))
    rank_two = entropy_interval(Q(25, 32), *[Q(1, 32)] * 7)[1] / (3 * P)
    rank_three = entropy_interval(Q(49, 64), *[Q(1, 64)] * 15)[1] / (4 * P)
    medium = binary_interval(Q(3, 16))[1] / Q(3, 16)
    large = (rank_one_three / (3 * P), (h_quarter / 4 + Q(1, 4)) / P,
             rank_two, rank_three)
    charges = (
        medium,
        (1 + BLEND) * h_quarter / Q(1, 4),
        (1 - BLEND) * a_hi / P,
        ((1 - BLEND) * c1 + BLEND / 4) / P,
        ((1 - BLEND) * c2 + BLEND * h_quarter / 2) / P,
        c3 / P,
        ((1 - BLEND) * b + BLEND / 2) / (2 * P),
        ((1 - BLEND) * (b - a_lo + c1) + BLEND * b_active) / (2 * P),
        (b - a_lo + c2) / (2 * P),
        *large,
    )
    low_profile = (medium, c3 / P, (b - a_lo + c2) / (2 * P), *large)
    assert active_lo > 1
    assert max(charges) < BOUND
    assert max(low_profile) < LOW_PROFILE_BOUND
    return len(charges) + len(low_profile) + 1


def spectrum(truth):
    return [Q(value**2, len(truth)**2) for value in walsh(truth)]


def marginal(weights, coordinates):
    mask = sum(1 << j for j in coordinates)
    masses = Counter()
    for index, weight in enumerate(weights):
        masses[index & mask] += weight
    return [masses[index] for index in subcube_indices(coordinates)]


def influences(truth, coordinates):
    return {i: Q(sum(v != truth[x ^ (1 << i)] for x, v in enumerate(truth)), len(truth))
            for i in coordinates}


def activation_rank(restricted_influences):
    positive = set(value for value in restricted_influences.values() if value)
    if not positive:
        return None
    assert len(positive) == 1 and 0 not in restricted_influences.values()
    value, = positive
    assert value.numerator == 1 and value.denominator.bit_count() == 1
    return value.denominator.bit_length() - 1


def verify_component(truth, coordinates, block, weights, cases):
    indices = subcube_indices(block)
    outside = subcube_indices(coordinates - block)
    local = range(len(block))
    active_laws = []
    for y in outside:
        restriction = [truth[x | y] for x in indices]
        local_influences = influences(restriction, local)
        rank = activation_rank(local_influences)
        if rank is not None:
            active_laws.append((rank, spectrum(restriction)))
    ranks = set(rank for rank, _ in active_laws)
    assert len(ranks) == 1
    rank, = ranks
    assert Q(len(active_laws), len(outside)) == 2**rank * P
    marginal_law = marginal(weights, block)
    assert marginal_law == [
        (Q(len(outside) - len(active_laws)) * (index == 0)
         + sum(law[index] for _, law in active_laws)) / len(outside)
        for index in range(len(indices))
    ]
    if rank >= 2:
        reference = active_laws[0][1]
        power = 2**rank
        assert reference[0] == (1 - Q(1, power))**2
        assert Counter(w for w in reference[1:] if w) == {Q(1, power**2): 2*power - 1}
        assert all(law == reference for _, law in active_laws)
    if rank == 1 and len(block) in (2, 3):
        supports = {frozenset(i for i, w in enumerate(law) if w)
                    for _, law in active_laws}
        assert len(supports) <= 2
        assert all(len(support) == 4 for support in supports)
        assert sum(map(len, supports)) == len(set().union(*supports))
        assert all(set(law) <= {Q(0), Q(1, 4)} for _, law in active_laws)
    cases["component", len(block), rank] += 1


def verify_probe(truth, i, medium, weights, cases):
    support = {x for x, v in enumerate(truth) if v != truth[x ^ (1 << i)]}
    anchor = next(iter(support))
    for rank in range(min(3, len(medium)), -1, -1):
        for chosen in combinations(sorted(medium), rank):
            shifts = subcube_indices(chosen)
            if any(anchor ^ shift in support for shift in shifts[1:]):
                continue
            mask = sum(1 << j for j in chosen)
            counts = Counter()
            for s, w in enumerate(weights):
                if s & (1 << i):
                    counts[s & mask] += w
            assert set(counts) == set(shifts)
            assert all(w == P / 2**rank for w in counts.values())
            cases["probe", rank] += 1
            return
    raise AssertionError("The empty probe should always exist")


def verify_small_component_ranks(truth, block, medium, high, cases):
    if len(block) > 2:
        return
    retained = sorted(block | medium)
    positions = [retained.index(i) for i in block]
    indices = subcube_indices(retained)
    outside = subcube_indices(high)
    ranks = set()
    active = 0
    for y in outside:
        restriction = [truth[x | y] for x in indices]
        rank = activation_rank(influences(restriction, positions))
        if rank is not None:
            ranks.add(rank)
            active += 1
    rank, = ranks
    assert Q(active, len(outside)) == 2**rank * P
    cases["small", len(block), rank] += 1


def verify(truth, n, cases):
    coordinates = set(range(n))
    profile = influences(truth, coordinates)
    low = {i for i, value in profile.items() if value == P}
    medium = {i for i, value in profile.items() if P < value < Q(1, 4)}
    high = {i for i, value in profile.items() if value >= Q(1, 4)}
    assert all(value == 0 or i in low | medium | high for i, value in profile.items())
    assert all(profile[i] >= Q(3, 16) for i in medium)

    weights = spectrum(truth)
    assert sum(weights) == 1
    active_influence = sum(profile.values())
    if active_influence:
        entropy_upper = entropy_interval(*(w for w in weights if w))[1]
        assert entropy_upper <= (BOUND if high else LOW_PROFILE_BOUND) * active_influence
    edges = {i: {j for j in low - {i} if pair_diff(truth, 1 << i, 1 << j)}
             for i in low}
    for block in components(low, edges):
        verify_component(truth, coordinates, block, weights, cases)
        verify_small_component_ranks(truth, block, medium, high, cases)
    for i in low:
        verify_probe(truth, i, medium, weights, cases)


def main():
    scalars = verify_scalars()
    cases = Counter()
    exhaustive = 1 << 16
    for table in range(exhaustive):
        verify([(table >> x) & 1 for x in range(16)], 4, cases)
    rng = Random(20261208)
    sampled = 0
    for n in range(5, 10):
        allowed = [sum(1 << j for j in group) for d in range(1, 5)
                   for group in combinations(range(n), d)]
        for _ in range(80):
            monomials = rng.sample(allowed, rng.randint(1, min(20, len(allowed))))
            verify(truth_from_anf(n, monomials), n, cases)
            sampled += 1
    # Bits x,a,b,c,d,e,f have masks 1,2,4,8,16,32,64.
    examples = (
        (4, [15]),                    # Rank-three point block
        (4, [15, 8]),                 # Rank-two point block
        (5, [27, 8, 16]),            # Rank-one pair
        (5, [27, 30, 8, 16]),         # Rank-one path on three low bits
        (6, [51, 54, 60, 16, 32]),    # Rank-one path on four low bits
        (7, [15, 114, 116, 120]),     # Rank-three medium probe on a singleton
        (7, [15, 114, 116, 120, 8]),
        (7, [15, 114, 116, 120, 8, 4]),
        (7, [15, 116, 120]),          # Pair with two medium directions
        (7, [15, 116, 120, 8]),
        (7, [15, 116, 120, 8, 4]),
    )
    for n, monomials in examples:
        verify(truth_from_anf(n, monomials), n, cases)
    required = {
        *(("small", 1, rank) for rank in range(4)),
        *(("small", 2, rank) for rank in range(1, 4)),
        *(("probe", rank) for rank in range(4)),
        ("component", 3, 1), ("component", 4, 1),
        ("component", 3, 2), ("component", 4, 3),
    }
    assert required <= cases.keys(), sorted(required - cases.keys())
    print(f"{scalars} rational scalar comparisons, {exhaustive} four-bit tables, "
          f"{sampled + len(examples)} larger or targeted quartics, "
          f"and {sum(cases.values())} component, rank, and probe checks passed.")


if __name__ == "__main__":
    main()
