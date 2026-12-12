"""Finite checks for the all-orders small-deletion expansion. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random


def subsequence(x, sites):
    return "".join(x[i] for i in sites)


def count(x, y):
    dp = [1] + [0] * len(y)
    for i, bit in enumerate(x):
        for j in range(min(i + 1, len(y)), 0, -1):
            if y[j - 1] == bit:
                dp[j] += dp[j - 1]
    return dp[-1]


def greedy(x, y):
    i = -1
    for a in y:
        i = x.index(a, i + 1)
        yield i


def extremes(x, y):
    left = list(greedy(x, y))
    right = [len(x) - 1 - i for i in greedy(x[::-1], y[::-1])][::-1]
    return left, right


def mismatch_code(n, actual, other):
    """An injective version of the counting description in (10)."""
    matches = [(-1, -1)]
    matches += [(i, a) for i, (a, b) in enumerate(zip(actual, other)) if a == b]
    matches.append((len(actual), n))
    marks, choices = [], []
    for (i, a), (j, b) in zip(matches, matches[1:]):
        if j == i + 1:
            continue
        t = next(h for h in range(a + 1, b) if h not in actual)
        before = sum(r < t for r in actual[i + 1:j])
        marks.append((t, before, j - i - 1 - before))
        choices.extend(other[i + 1:j])
    return tuple(marks), tuple(choices)


def check_pairs():
    cases = 0
    for n in range(1, 10):
        words = ["".join(w) for w in product("01", repeat=n)]
        for j in range(n + 1):
            kept = list(combinations(range(n), n - j))
            for a in kept:
                codes = set()
                counts = {}
                for b in kept:
                    q = sum(x != y for x, y in zip(a, b))
                    code = mismatch_code(n, a, b)
                    assert code not in codes
                    codes.add(code)
                    counts[q] = counts.get(q, 0) + 1
                    if n <= 7:
                        assert sum(all(w[x] == w[y] for x, y in zip(a, b))
                                   for w in words) == 2 ** (n - q)
                    cases += 1
                for q, number in counts.items():
                    assert number <= 2**j * comb(q + 2*j, 2*j) * comb(q + j, j)
    return cases


def bad(x, k):
    # Longest matching pair of subsequences with no shared rank-site pair.
    row = [0] * (len(x) + 1)
    for i, a in enumerate(x):
        new = [0]
        for j, b in enumerate(x):
            value = row[j] + 1 if a == b and i != j else 0
            new.append(max(new[-1], row[j+1], value))
        row = new
    return row[-1] >= len(x) - 5*k


def check_masks():
    rng = Random(1201226)
    tested = restored = 0
    # The deterministic lemma allows arbitrary k. Increase k/L here to
    # exercise multi-deletion cases, bad neighbors and dense blocks.
    for k, size in [(1, 36), (2, 72)]:
        for trial in range(24):
            blocks = ["".join(rng.choices("01", k=size)) for _ in range(10)]
            if trial % 2:
                blocks[trial % 10] = "0" * size
            x = "".join(blocks)
            flags = [bad(w, k) for w in blocks]
            old, new = set(), set()
            for i in range(len(blocks)):
                number = k + int((trial + i) % 7 == 0)
                mask = set(rng.sample(range(i*size, (i+1)*size), number))
                old.update(mask)
                if number <= k and not any(flags[max(i-1, 0):i+2]):
                    new.update(mask)
            assert new
            restored += len(old - new)
            y = subsequence(x, (i for i in range(len(x)) if i not in new))
            lo, hi = extremes(x, y)
            assert {i // size for i, j in zip(lo, hi) if i == j} == set(range(10))
            tested += 1
    return tested, restored


def check_clipping():
    # Exponentiate the clipped telescoping identity, avoiding logarithms.
    cases = 0
    for n in range(1, 8):
        for w in product("01", repeat=n):
            x = "".join(w)
            for mask in product((False, True), repeat=n):
                def value(i, j):
                    i, j = max(i, 0), min(j, n)
                    return count(x[i:j], subsequence(x, (p for p in range(i, j) if mask[p])))
                y = subsequence(x, (p for p in range(n) if mask[p]))
                lo, hi = extremes(x, y)
                cuts = [-1] + [i for i, j in zip(lo, hi) if i == j] + [n]
                r = max(b - a for a, b in zip(cuts, cuts[1:])) + 1
                starts = range(1 - 2*r, n)
                assert prod(value(i, i+2*r) for i in starts) == (
                    count(x, y)**r * prod(value(i, i+r) for i in starts))
                cases += 1
    return cases


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(a):
    size = len(a)
    rows = [row[:] + [F(i == j) for j in range(size)] for i, row in enumerate(a)]
    for i in range(size):
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(size):
            if i != j:
                rows[j] = [x - rows[j][i]*y for x, y in zip(rows[j], rows[i])]
    return [row[size:] for row in rows]


def thin(mats, d):
    size = len(mats[0])
    system = [[(F(i == j) - d*sum(m[i][j] for m in mats))/(1-d)
               for j in range(size)] for i in range(size)]
    return [multiply(inverse(system), m) for m in mats]


def check_signed():
    cases = 0
    for memory in range(1, 5):
        size = 2**memory
        mats = [[[F(0)] * size for _ in range(size)] for _ in range(2)]
        for i in range(size):
            for a in range(2):
                # Doubly stochastic sum, a context-dependent bias.
                mats[a][i][(2*i+a) % size] = F(1, 2) + F((-1)**(i.bit_count()+a), 1000)
        d = F(1, 2000)
        signed = thin(mats, -d/(1-d))
        assert any(x < 0 for m in signed for row in m for x in row) == (memory > 1)
        assert thin(signed, d) == mats
        for s in range(1, memory+1):
            for word in product(range(2), repeat=s):
                def scaled(ms):
                    ans = ms[word[0]]
                    for a in word[1:]:
                        ans = multiply(ans, ms[a])
                    return [[x*2**s for x in row] for row in ans]
                q, b = scaled(mats), scaled(signed)
                for u, v in zip(q, b):
                    assert abs(sum(u)-1) <= F(1, 32)
                    assert sum(abs(x-y) for x, y in zip(u, v)) <= F(1, 32)
                    if s == memory:
                        assert sum(x != 0 for x in u) == 1
                    cases += 1
    return cases


if __name__ == "__main__":
    print("ordered pairs", check_pairs())
    print("modified masks and restored sites", check_masks())
    print("clipped identities", check_clipping())
    print("signed inverse rows", check_signed())
