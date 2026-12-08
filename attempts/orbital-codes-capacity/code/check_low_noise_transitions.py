"""Exact integer and rational certificates for the first two abelian BSC transitions."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, prod

SCALE = 1 << 56
assert 2 * F(1, 3)**37 / (37 * (1 - F(1, 9))) < F(1, SCALE)
GROUPS = (
    (1,), (2,), (3,), (4,), (2, 2), (5,), (6,), (7,),
    (8,), (4, 2), (2, 2, 2), (9,), (3, 3), (10,), (11,),
    (12,), (6, 2), (13,), (14,), (15,),
    (16,), (8, 2), (4, 4), (4, 2, 2), (2, 2, 2, 2), (17,),
)


def ceil_ratio(numerator, denominator):
    return -(-numerator // denominator)


def unit_log(num, den):
    """Enclose SCALE * ln(num / den) for 1 <= num / den <= 2."""
    z_num, z_den = num - den, num + den
    low = SCALE * z_num // z_den
    high = ceil_ratio(SCALE * z_num, z_den)
    square_num, square_den = z_num**2, z_den**2
    lower, upper = 0, 0
    for odd in range(1, 36, 2):
        lower += 2 * low // odd
        upper += ceil_ratio(2 * high, odd)
        low = low * square_num // square_den
        high = ceil_ratio(high * square_num, square_den)
    # 2 * (1/3)**37 / (37 * (1 - 1/9)) < 1 / SCALE.
    return lower, upper + 1


LOG_TWO = unit_log(2, 1)


@lru_cache(maxsize=131072)
def log_bounds(num, den):
    """Enclose SCALE * ln(num / den) for positive integers num and den."""
    if num < den:
        low, high = log_bounds(den, num)
        return -high, -low
    shift = num.bit_length() - den.bit_length()
    if num < den << shift:
        shift -= 1
    low, high = unit_log(num, den << shift)
    return low + shift * LOG_TWO[0], high + shift * LOG_TWO[1]


def translations(group):
    points = list(product(*(range(m) for m in group)))
    position = {point: i for i, point in enumerate(points)}
    return [
        [position[tuple((a + b) % m for a, b, m in zip(point, lag, group))]
         for point in points]
        for lag in points
    ]


def translate(seed, perm):
    return sum(((seed >> i) & 1) << j for i, j in enumerate(perm))


def automorphisms(group):
    """A list of invertible coordinate relabelings that normalize translations."""
    points = list(product(*(range(m) for m in group)))
    position = {point: i for i, point in enumerate(points)}
    permutations = []
    for i, m in enumerate(group):
        for unit in range(2, m):
            if gcd(unit, m) == 1:
                permutations.append([
                    position[x[:i] + (unit*x[i] % m,) + x[i+1:]] for x in points
                ])
        for j, n in enumerate(group):
            if i != j:
                step = m // gcd(m, n)
                permutations.append([
                    position[x[:i] + ((x[i]+step*x[j]) % m,) + x[i+1:]]
                    for x in points
                ])
    return permutations


def representatives(size, translations):
    """Every binary word lies in exactly one of these translation orbits."""
    seen = set()
    for word in range(1 << size):
        if word in seen:
            continue
        orbit = {translate(word, perm) for perm in translations}
        seen.update(orbit)
        yield word, len(orbit)


def mark_equivalent(seed, seen, normalizers, mask):
    visited = {seed}
    pending = [seed]
    while pending:
        word = pending.pop()
        neighbors = [translate(word, perm) for perm in normalizers]
        neighbors.append(word ^ mask)
        for other in neighbors:
            if other not in visited:
                visited.add(other)
                pending.append(other)
    seen.update(visited)


def profile(size, orbit, outputs):
    """Represent the noisy output law as a multiset of distance histograms."""
    frequencies = Counter()
    for y, multiplicity in outputs:
        counts = [0] * (size + 1)
        for x in orbit:
            counts[(x ^ y).bit_count()] += 1
        frequencies[tuple(counts)] += multiplicity
    assert sum(frequencies.values()) == 1 << size
    return size, len(orbit), tuple(sorted(frequencies.items()))


def block(group, seed):
    size = prod(group)
    perms = translations(group)
    outputs = representatives(size, perms)
    return profile(size, {translate(seed, perm) for perm in perms}, outputs)


def all_blocks():
    signatures = set()
    seeds = 0
    seven = block((7,), 11)
    pair_product = block((4,), 3)
    for group in GROUPS:
        size = prod(group)
        full = (1 << size) - 1
        seen = set()
        perms = translations(group)
        outputs = list(representatives(size, perms))
        # Unit translations generate the full translation group.
        generators = [perms[prod(group[i+1:])]
                      for i, m in enumerate(group) if m > 1]
        normalizers = generators + automorphisms(group)
        for seed, _ in outputs:
            if seed in seen:
                continue
            mark_equivalent(seed, seen, normalizers, full)
            seeds += 1
            orbit = {translate(seed, perm) for perm in perms}
            signature = profile(size, orbit, outputs)
            if signature == pair_product:
                assert group == (4,) and orbit == {3, 6, 12, 9}
            if signature == seven:
                assert seed.bit_count() in (3, 4)
                assert all((x ^ y).bit_count() == 4 for x in orbit for y in orbit if x != y)
            signatures.add(signature)
        assert len(seen) == full + 1
    return signatures, seeds


@lru_cache(maxsize=65536)
def info(signature, p):
    """Enclose SCALE times mutual information in nats per coordinate."""
    size, inputs, histograms = signature
    a, b = p.numerator, p.denominator
    row = [a**d * (b-a)**(size-d) for d in range(size + 1)]
    output_den = inputs * b**size
    low, high = 0, 0
    for counts, multiplicity in histograms:
        mass = sum(c * w for c, w in zip(counts, row))
        log_low, log_high = log_bounds(output_den, mass)
        low += multiplicity * mass * log_low
        high += multiplicity * mass * log_high
    low //= size * output_den
    high = ceil_ratio(high, size * output_den)

    if a == 0:
        return low, high
    p_low, p_high = log_bounds(b, a)
    q_low, q_high = log_bounds(b, b-a)
    noise_low = (a*p_low + (b-a)*q_low) // b
    noise_high = ceil_ratio(a*p_high + (b-a)*q_high, b)
    return low - noise_high, high - noise_low


def count_bound(signature):
    size, inputs, _ = signature
    return ceil_ratio(log_bounds(inputs, 1)[1], size)


def check_dominance(winner, loser, start, end):
    """Use data processing to compare every p in each accepted cell."""
    todo = [(start, end, 0)]
    cells = 0
    bound = count_bound(loser)
    while todo:
        lo, hi, depth = todo.pop()
        lower = info(winner, hi)[0]
        if lower > bound or lower > info(loser, lo)[1]:
            cells += 1
            continue
        assert depth < 16, (winner[:2], loser[:2], lo, hi)
        mid = (lo + hi) / 2
        todo.extend(((lo, mid, depth + 1), (mid, hi, depth + 1)))
    return cells


def multiply_intervals(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def output_entropy_derivative(signature, lo, hi):
    """Enclose (d/dp) H(Y)/size in nats throughout [lo, hi]."""
    size, inputs, histograms = signature
    weights = [
        (lo**d * (1-hi)**(size-d), hi**d * (1-lo)**(size-d))
        for d in range(size + 1)
    ]
    slopes = []
    for d in range(size + 1):
        k = size - d
        pos_lo = d * lo**(d-1) * (1-hi)**k if d else F(0)
        pos_hi = d * hi**(d-1) * (1-lo)**k if d else F(0)
        neg_lo = k * lo**d * (1-hi)**(k-1) if k else F(0)
        neg_hi = k * hi**d * (1-lo)**(k-1) if k else F(0)
        slopes.append((pos_lo-neg_hi, pos_hi-neg_lo))
    lower, upper = F(0), F(0)
    for counts, multiplicity in histograms:
        q_lo, q_hi = [sum(c*w[j] for c, w in zip(counts, weights)) / inputs
                      for j in range(2)]
        slope = tuple(sum(c*w[j] for c, w in zip(counts, slopes)) / inputs
                      for j in range(2))
        neg_log = (F(log_bounds(q_hi.denominator, q_hi.numerator)[0], SCALE),
                   F(log_bounds(q_lo.denominator, q_lo.numerator)[1], SCALE))
        a, b = multiply_intervals(slope, neg_log)
        lower += multiplicity * a
        upper += multiplicity * b
    return lower / size, upper / size


def check_crossing(after, before, start, end, root_lo, root_hi):
    cells = 64
    for i in range(cells):
        lo = start + (end-start) * F(i, cells)
        hi = start + (end-start) * F(i+1, cells)
        assert (output_entropy_derivative(after, lo, hi)[0]
                > output_entropy_derivative(before, lo, hi)[1])
    assert start <= root_lo < root_hi <= end
    assert info(before, root_lo)[0] > info(after, root_lo)[1]
    assert info(after, root_hi)[0] > info(before, root_hi)[1]
    return cells


def main():
    blocks, seeds = all_blocks()
    pair, pulse, seven = block((2,), 1), block((3,), 1), block((7,), 11)
    pair_product = block((4,), 3)
    assert pair_product == profile(4, {3, 6, 12, 9}, ((y, 1) for y in range(16)))
    assert {pair, pulse, seven, pair_product} <= blocks

    start, end = F(1, 48), F(1, 5)
    # ln(s)/s decreases for s >= 3. Seven's own rate is nonincreasing.
    assert info(seven, end)[0] > ceil_ratio(log_bounds(18, 1)[1], 18)
    segments = [(pulse, start, F(".135")), (pair, F(".135"), F(".160")),
                (seven, F(".160"), end)]
    cells = 0
    for loser in sorted(blocks - {pair, pulse, seven, pair_product}):
        for winner, lo, hi in segments:
            cells += check_dominance(winner, loser, lo, hi)
    for winner, loser, lo, hi in [
        (pulse, pair, start, F(".134")),
        (pair, pulse, F(".136"), end),
        (pulse, seven, start, F(".136")),
        (pair, seven, F(".136"), F(".159")),
        (seven, pair, F(".162"), end),
    ]:
        cells += check_dominance(winner, loser, lo, hi)
    slope_cells = check_crossing(pair, pulse, F(".134"), F(".136"),
                                 F(".1346421941"), F(".1346421942"))
    slope_cells += check_crossing(seven, pair, F(".159"), F(".162"),
                                  F(".1603993453"), F(".1603993454"))
    assert info(pulse, start)[0] > ceil_ratio(LOG_TWO[1], 2)
    print(f"{seeds} orbit representatives, {len(blocks)} distance-histogram signatures")
    print(f"{cells} dominance cells, {slope_cells} derivative cells")
    print("Certified transitions in (0.1346421941, 0.1346421942) "
          "and (0.1603993453, 0.1603993454)")


if __name__ == "__main__":
    main()
