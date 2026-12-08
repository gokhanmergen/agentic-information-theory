"""Exact finite checks for the fixed-code two-layer extension argument."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def words(q, length):
    return tuple(product(range(q), repeat=length))


def minimum_label(window, width):
    cyclic = window + window[:width - 1]
    return min(cyclic[i:i + width] for i in range(len(window)))


def check_window_bounds():
    checks = 0
    for q, limit in ((2, 9), (3, 6)):
        for h in range(2, limit + 1):
            for d in range(1, min(h - 1, 3) + 1):
                samples = words(q, h + d)
                for width in range(1, h - d + 1):
                    labels = {w: minimum_label(w, width) for w in words(q, h)}
                    pairs = Counter((labels[w[:h]], labels[w[d:]]) for w in samples)
                    marginal = Counter(labels.values())
                    assert max(marginal.values()) <= h * q ** (h - width)
                    for threshold in marginal:
                        crossing = sum(n for (x, y), n in pairs.items() if x <= threshold < y)
                        assert crossing * h <= (d + width - 1) * len(samples)
                        checks += 1
    return checks


def shadow_count(compatible, chosen, k):
    return sum(w[:k] in chosen or w[-k:] in chosen for w in compatible)


def check_shadow_identity():
    checks = 0
    cases = (
        (2, 1, {(0,)}, {(1,)}),
        (2, 2, {(0, 0), (0, 1)}, {(0, 1), (1, 0)}),
        (2, 2, {(0, 0), (0, 1), (1, 1)}, {(0, 0), (1, 0), (1, 1)}),
        (3, 1, {(0,), (1,)}, {(1,), (2,)}),
    )
    for q, m, left, right in cases:
        u = Fraction(len(left), q ** m)
        for d, h in ((1, 3), (2, 2)):
            start = m + d
            k = 2 * m + 2 * d + h
            k_candidates = [w for w in words(q, k) if w[:m] in left and w[-m:] in right]
            compatible = [w for w in words(q, k + d) if w[:m] in left and w[-m:] in right]
            guards = words(q, m + d)
            l = Fraction(sum(w[:m] in left and w[-m:] in left for w in guards), len(guards))
            r = Fraction(sum(w[:m] in right and w[-m:] in right for w in guards), len(guards))
            for width in range(1, h + 1):
                labels = {w: minimum_label(w, width) for w in words(q, h)}
                for threshold in set(labels.values()):
                    def marked(window):
                        return labels[window] <= threshold

                    x = Fraction(sum(marked(w) for w in labels), len(labels))
                    joint = Fraction(
                        sum(marked(w[:h]) and marked(w[d:]) for w in words(q, h + d)),
                        q ** (h + d),
                    )
                    chosen = {w for w in k_candidates if marked(w[start:start + h])}
                    assert Fraction(len(chosen), q ** k) == u * u * x
                    actual = Fraction(shadow_count(compatible, chosen, k), q ** (k + d))
                    assert actual == u * (l + r) * x - l * r * joint
                    checks += 1
    return checks


def check_binary_favorable_words():
    checks = 0
    bits = words(2, 1)
    for m in range(1, 4):
        borders = words(2, m)
        k = 2 * m
        for half in combinations(borders, len(borders) // 2):
            allowed = set(half)
            left_cost = {x: sum((z + x)[:m] in allowed for z in bits) for x in allowed}
            right_cost = {y: sum((y + z)[-m:] in allowed for z in bits) for y in allowed}
            left_gap = Fraction(sum(2 - cost for cost in left_cost.values()), 2 ** (m + 1))
            right_gap = Fraction(sum(2 - cost for cost in right_cost.values()), 2 ** (m + 1))
            assert min(left_gap, right_gap) >= Fraction(1, 4 * m)
            good = sorted(x + y for x in allowed for y in allowed
                          if left_cost[x] <= 1 and right_cost[y] <= 1)
            assert Fraction(len(good), 2 ** k) >= left_gap * right_gap
            compatible = [w for w in words(2, k + 1)
                          if w[:m] in allowed and w[-m:] in allowed]
            for n in range(len(good) + 1):
                assert shadow_count(compatible, set(good[:n]), k) <= 2 * n
                checks += 1
    return checks


def check_singleton_obstruction():
    m, d, k = 6, 3, 12
    blocks = words(2, 3)[:6]
    allowed = {x + y for x in blocks for y in blocks} - {x + x for x in blocks[:4]}
    assert len(allowed) == 32
    compatible = [w for w in words(2, k + d) if w[:m] in allowed and w[-m:] in allowed]
    assert len(compatible) == 2 ** (k + d - 2)
    prefixes = Counter(w[:k] for w in compatible)
    suffixes = Counter(w[-k:] for w in compatible)
    loops = Counter(w[:k] for w in compatible if w[:k] == w[-k:])
    losses = [prefixes[x + y] + suffixes[x + y] - loops[x + y]
              for x in allowed for y in allowed]
    assert min(losses) == 10 > 2 ** d
    return len(losses)


def check_four_lengths():
    seed = {(0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 1, 0)}
    assert sum(Fraction(1, 2 ** len(w)) for w in seed) == Fraction(1, 2)

    def respects_seed(word):
        return all(word[:len(w)] != w and word[-len(w):] != w for w in seed)

    k = 8
    k_words = [w for w in words(2, k) if respects_seed(w)]
    final_words = [w for w in words(2, k + 1) if respects_seed(w)]
    singleton = min(k_words, key=lambda w: shadow_count(final_words, {w}, k))
    final_words = [w for w in final_words if w[:k] != singleton and w[-k:] != singleton]
    code = seed | {singleton} | set(final_words[:2 ** (k - 1) - 2])
    assert Counter(map(len, code)) == {2: 1, 4: 4, 8: 1, 9: 126}
    assert all(x == y or (y[:len(x)] != x and y[-len(x):] != x) for x in code for y in code)


def check_explicit_window_size():
    for m in range(1, 10001):
        log_m = (m - 1).bit_length()
        h = 2 ** 14 * m ** 4 * (1 + log_m)
        width = 2 * (h - 1).bit_length()
        assert width + 1 <= h
        error = Fraction(h, 2 ** width) + Fraction(width, h)
        assert error <= Fraction(1, 256 * m ** 4)
        minimum_delta = Fraction(9, 256 * m ** 2)
        assert Fraction(9, 16) ** 2 * error <= minimum_delta ** 2


if __name__ == "__main__":
    print(f"{check_window_bounds():,} shifted-window bounds")
    print(f"{check_shadow_identity():,} exact shadow identities")
    print(f"{check_binary_favorable_words():,} favorable-subset counts")
    print(f"{check_singleton_obstruction():,} singleton placements in the obstruction")
    check_four_lengths()
    check_explicit_window_size()
    print("Four-length boundary profile and 10,000 explicit window sizes verified")
