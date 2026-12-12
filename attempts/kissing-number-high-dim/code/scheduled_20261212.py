"""Exact finite checks for the December 12 kissing-number attempt.

All coordinates are scaled by sqrt(8). Run with ordinary Python 3 (assertions on).
"""
from itertools import combinations, product


def roots(d):
    for i, j in combinations(range(d), 2):
        for a, b in product((-2, 2), repeat=2):
            v = [0] * d
            v[i], v[j] = a, b
            yield tuple(v)


def double_e8():
    e8 = set(roots(8))
    e8.update(s for s in product((-1, 1), repeat=8) if s.count(-1) % 2 == 0)
    assert len(e8) == 240
    zero = (0,) * 8
    return {x + zero for x in e8} | {zero + x for x in e8}


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def minus(x):
    return tuple(-a for a in x)


def check_small_clique_boundary():
    # One E8 shell realizes the 12 + 32 + 12 split at the small-clique bound.
    x = (2, 2) + (0,) * 14
    shell = {tuple(2 * a - b for a, b in zip(y, x))
             for y in double_e8() if dot(x, y) == 4}
    assert len(shell) == 56 and all(dot(v, v) == 24 for v in shell)
    b, c = next((b, c) for b, c in combinations(sorted(shell), 2) if dot(b, c) == -8)
    axis = tuple(u + v for u, v in zip(b, c))
    assert sum(dot(b, v) == dot(c, v) == 8 for v in shell) == 10
    counts = [sum(dot(axis, v) == t for v in shell) for t in (-16, 0, 16)]
    assert counts == [12, 32, 12]
    print("E8 projected shell", counts)


def check(name, code, *, extremal_size=False):
    d = len(next(iter(code)))
    m, k = len(code), 4 * (d - 2)
    assert all(dot(x, x) == 8 for x in code)
    shell = {x: set() for x in code}
    # 512 F(t) = u(u+4)^2 for u = 8t
    energy = m * 8 * 12**2
    for x, y in combinations(code, 2):
        u = dot(x, y)
        assert u <= 0 or u == 4
        energy += 2 * u * (u + 4)**2
        if u == 4:
            shell[x].add(y)
            shell[y].add(x)

    unseen = set(code)
    sizes = []
    while unseen:
        start = len(unseen)
        stack = [unseen.pop()]
        while stack:
            new = shell[stack.pop()] & unseen
            unseen.difference_update(new)
            stack.extend(new)
        sizes.append(start - len(unseen))

    full = {x for x in code if len(shell[x]) == k}
    assert max(map(len, shell.values())) <= k
    # In dimension 16 the local classification need not hold.
    if d >= 17:
        for x in full:
            assert all(tuple(a - b for a, b in zip(x, y)) in shell[x]
                       for y in shell[x])

    unpaired = {x for x in code if minus(x) not in code}
    bad = code - full
    deficit = sum(k - len(shell[x]) for x in bad)
    direct, indirect = set(), set()
    for x in full & unpaired:
        for y in shell[x]:
            if y in bad:
                direct.add((y, x))
            else:
                z = tuple(a - b for a, b in zip(y, x))
                assert z in bad - unpaired and y in shell[z]
                indirect.add((z, y))
    assert len(direct) + len(indirect) == k * len(full & unpaired)
    assert len(direct) <= (k - 1) * len(bad)
    assert len(indirect) <= (k - 1) * len(bad - unpaired)
    assert len(unpaired) <= 2 * deficit
    assert not bad or len(unpaired) < 2 * deficit
    upper = 512 * (2 * d - 2) * m + 128 * (len(unpaired) - 2 * deficit)
    assert 512 * m**2 <= d * energy <= d * upper
    if extremal_size:
        assert m == 2 * d * (d - 1) and energy == upper
    print(name, "components", sorted(sizes), "unpaired", len(unpaired),
          "deficit", deficit, "charges", len(direct), len(indirect))
    return sorted(sizes), len(direct), len(indirect)


if __name__ == "__main__":
    assert __debug__, "run without -O"
    check_small_clique_boundary()
    assert check("D16", set(roots(16)), extremal_size=True)[0] == [480]
    assert check("E8 + E8", double_e8(), extremal_size=True)[0] == [240, 240]
    code = set(roots(17))
    check("D17", code, extremal_size=True)
    x = (2, 2) + (0,) * 15
    y = (0, 0, 2, 2) + (0,) * 13
    check("D17 minus one", code - {x})
    _, first, second = check("D17 minus two", code - {x, y})
    assert first and second
    check("D17 positive half", {v for v in code if v > minus(v)})
