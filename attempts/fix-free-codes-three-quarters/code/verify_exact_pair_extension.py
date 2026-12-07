#!/usr/bin/env python3
"""Exact finite checks for the two-layer fix-free extension proof."""

from fractions import Fraction as F
from itertools import combinations, product


def words(q, length):
    for letters in product(map(str, range(q)), repeat=length):
        yield "".join(letters)


def avoids(word, code):
    return all(not word.startswith(c) and not word.endswith(c) for c in code)


def sampling_probability(size, chosen):
    if size < 2:
        return F(0)
    return F(chosen * (chosen - 1), size * (size - 1))


def check_word_model(q, code, m, k, d, shared_position=None, exhaust=False):
    assert all(1 <= len(word) <= m for word in code)
    assert all(avoids(c, set(code) - {c}) for c in code)
    p = sum((F(1, q ** len(word)) for word in code), F(0))
    u = 1 - p
    last = k + d
    scale = q**last
    universe = {word for word in words(q, k) if avoids(word, code)}
    size = len(universe)
    assert size == u**2 * q**k

    available = [word for word in words(q, last) if avoids(word, code)]
    assert len(available) == u**2 * scale
    ends = [(word[:k], word[-k:]) for word in available]
    edges = [(x, y) for x, y in ends if x in universe and y in universe]
    loops = sum(x == y for x, y in edges)
    assert len(edges) == u**4 * scale
    period_count = sum(
        avoids((base * (1 + k // d))[:k], code)
        for base in words(q, d)
    )
    assert loops == period_count
    if k % d >= 2 * m or (k % d == 0 and d >= 2 * m):
        assert loops * size == len(edges)

    if shared_position is not None:
        t = shared_position
        cell = {word for word in universe if word[t] == word[t + d] == "0"}
        assert len(cell) == F(size, q**2)
        assert sum(x in cell for x, _ in edges) == F(len(edges), q**2)
        assert sum(y in cell for _, y in edges) == F(len(edges), q**2)
        assert sum(x in cell and y in cell for x, y in edges) == F(len(edges), q**3)

    checks = 0
    if exhaust:
        for r in range(size + 1):
            total_joint = 0
            cases = 0
            for chosen in combinations(sorted(universe), r):
                subset = set(chosen)
                joint = sum(x in subset and y in subset for x, y in edges)
                actual = sum(x not in subset and y not in subset for x, y in ends)
                a = F(r, q**k)
                assert F(actual, scale) == u**2 - 2 * u * a + F(joint, scale)
                total_joint += joint
                cases += 1
            expectation = F(r, size) * loops
            expectation += sampling_probability(size, r) * (len(edges) - loops)
            assert F(total_joint, cases) == expectation
            checks += cases

    return size, len(edges), loops, checks


def check_sampling_bounds():
    checks = 0
    for q in range(2, 9):
        delta = F(q - 1, q**4)
        cell_fraction = F(1, q**2)
        for blocks in range(2, 44):
            size = blocks * q**2
            outside = size - blocks
            if outside - 1 < 1 / delta:
                continue
            outside_pair = 1 - 2 * cell_fraction + F(1, q**3)
            for r in range(2, size // 2 + 1):
                target = F(r, size)**2
                if r <= blocks:
                    lower = F(1, q**3) * sampling_probability(blocks, r)
                else:
                    c = F(r - blocks, outside)
                    lower = F(1, q**3) + 2 * (cell_fraction - F(1, q**3)) * c
                    lower += outside_pair * sampling_probability(outside, r - blocks)
                assert lower >= target
                marginal = F(r, size)
                assert 1 - 2 * marginal + lower >= (1 - marginal)**2
                checks += 1
    return checks


def check_lengths():
    checks = 0
    for m in range(1, 21):
        for k in range(6 * m, 12 * m + 2):
            for d in range(m, k - 2 * m + 1):
                b = k - d
                periodic = k % d >= 2 * m or (k % d == 0 and d >= 2 * m)
                if not periodic:
                    guards = (
                        range(m), range(d, d + m),
                        range(k - m, k), range(k + d - m, k + d),
                    )
                    assert any(
                        all(all(t + offset * d not in guard for guard in guards)
                            for offset in range(3))
                        for t in range(m, b - m)
                    )
                checks += 1
    return checks


def main():
    exhaustive = check_word_model(2, (), 1, 3, 1, exhaust=True)[3]
    exhaustive += check_word_model(2, ("0",), 1, 4, 2, exhaust=True)[3]
    for q, code, m, k, d, t in [
        (2, ("01",), 2, 8, 3, None),
        (2, ("01",), 2, 11, 2, 4),
        (2, ("0", "11"), 2, 12, 3, 2),
        (3, ("0",), 1, 7, 1, 3),
    ]:
        check_word_model(q, code, m, k, d, t)

    size, edges, loops, _ = check_word_model(2, ("01",), 2, 7, 2)
    assert (size, edges, loops) == (72, 162, 2)
    r = 32
    average = loops * F(r, size) + (edges - loops) * sampling_probability(size, r)
    assert average < F(1, 4)**2 * 2**9

    print(f"{exhaustive:,} subsets exhaustively checked")
    print(f"{check_sampling_bounds():,} fixed-size sampling comparisons checked")
    print(f"{check_lengths():,} length regimes checked")
    print("Guard counts, overlap counts, and periodic deficit witness passed")


if __name__ == "__main__":
    main()
