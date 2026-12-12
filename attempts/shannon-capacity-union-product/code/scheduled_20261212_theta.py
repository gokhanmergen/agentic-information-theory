"""Exact finite checks for the rank-three and bounded-codegree theta bounds.

Run with Python 3 and assertions enabled. No SDP or floating-point arithmetic.
"""
from collections import defaultdict
from itertools import combinations, product


def dot(x, y, p):
    return sum(a * b for a, b in zip(x, y)) % p


def projective_plane(p):
    return [(1, a, b) for a, b in product(range(p), repeat=2)] + [
        (0, 1, b) for b in range(p)
    ] + [(0, 0, 1)]


def check_bipartite(vertices, neighbors):
    color = {}
    for root in vertices:
        if root in color:
            continue
        color[root] = 0
        stack = [root]
        while stack:
            i = stack.pop()
            for j in vertices & neighbors[i]:
                if j not in color:
                    color[j] = 1 - color[i]
                    stack.append(j)
                assert color[i] != color[j]


def antiflags(p):
    points = projective_plane(p)
    labels = [(x, h) for x in points for h in points if dot(x, h, p)]
    assert len(labels) == (p*p+p+1)*p*p
    neighbors = [set() for _ in labels]
    for i, j in combinations(range(len(labels)), 2):
        x, h = labels[i]
        y, k = labels[j]
        if not dot(x, k, p) and not dot(y, h, p):
            neighbors[i].add(j)
            neighbors[j].add(i)
    exceptional = 0
    for i, j in combinations(range(len(labels)), 2):
        common = len(neighbors[i] & neighbors[j])
        x, h = labels[i]
        y, k = labels[j]
        if x != y and h != k:
            assert common <= 1
        elif common > 1:
            exceptional += 1
        if j in neighbors[i]:
            assert common == 1
    assert exceptional
    for side in (0, 1):
        fibers = defaultdict(set)
        for i, pair in enumerate(labels):
            fibers[pair[side]].add(i)
        for part in fibers.values():
            joined = set().union(*(neighbors[i] for i in part))
            assert not part & joined
            check_bipartite(joined, neighbors)
    print(f"PG(2,{p}): {len(labels)} antiflags, {exceptional} pairs with codegree > 1")


def polarity(p):
    points = projective_plane(p)
    # Symmetric Gram form for xz - y^2, with q+1 isotropic points.
    dual = [(z, -2*y, x) for x, y, z in points]
    rows = [{j for j, y in enumerate(points) if not dot(h, y, p)} for h in dual]
    assert all(len(r) == p+1 for r in rows)
    assert all(i in rows[j] for i, r in enumerate(rows) for j in r)
    assert all(len(a & b) == 1 for a, b in combinations(rows, 2))
    keep = [i for i, r in enumerate(rows) if i not in r]
    assert len(keep) == p*p
    for i, j in combinations(keep, 2):
        # Exactly one factor distinguishes each pair of diagonal words.
        assert (j in rows[i]) != (dot(dual[j], points[i], p) != 0)
    print(f"polarity q={p}: {len(keep)} diagonal words")


def quotient_square(rows, blocks, q, t):
    assert len(rows) == len(blocks)
    for i, row in enumerate(rows):
        assert len(row) == q and all(i in rows[j] for j in row)
        for j in range(i):
            assert len(row & rows[j]) == (0 if blocks[i] == blocks[j] else t)


def furedi(p, t):
    subgroup = {a for a in range(1, p) if pow(a, t, p) == 1}
    assert len(subgroup) == t
    points = sorted({min((a*x % p, a*y % p) for a in subgroup)
                     for x, y in product(range(p), repeat=2) if x or y})
    assert len(points)*t == p*p-1
    blocks = [y*pow(x, -1, p) % p if x else p for x, y in points]
    rows = [{j for j, y in enumerate(points) if dot(x, y, p) in subgroup}
            for x in points]
    quotient_square(rows, blocks, p, t)


def additive(d, modulus):
    q = 1 << d

    def multiply(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= modulus
        return z

    for x in range(1, q):
        assert len({multiply(x, y) for y in range(q)}) == q
    for b in range(d+1):
        vertices = list(product(range(q), range(q >> b)))
        rows = [{j for j, (u, v) in enumerate(vertices)
                 if (y ^ v) == (multiply(x, u) >> b)} for x, y in vertices]
        quotient_square(rows, [x for x, y in vertices], q, 1 << b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for p in (2, 3, 5):
        antiflags(p)
    for p in (3, 5, 7, 11, 13, 17, 19):
        polarity(p)
        for t in range(1, p):
            if (p-1) % t == 0:
                furedi(p, t)
    for d, poly in enumerate((0b11, 0b111, 0b1011, 0b10011, 0b100101), 1):
        additive(d, poly)
    print("All incidence, quotient square and diagonal checks passed.")
