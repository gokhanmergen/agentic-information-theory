"""Exact GF(2) checks for the ten-subspace construction (stdlib only)."""
from random import Random

from verify_sharp_parity_defect import apply_columns, defects, rank


def check(t, u, m, x, y, seed, parity):
    """Operators are lists of column bitmasks in the standard basis."""
    d = len(t)
    identity = [1 << j for j in range(d)]
    axes = [[v << (i*d) for v in identity] for i in range(4)]
    spaces = axes.copy()
    for maps in [(identity, identity, identity), (t, x, x), (u, m, identity),
                 (m, m, x), (identity, x, y)]:
        spaces.append([sum(v << (i*d) for i, v in enumerate(col))
                       for col in zip(identity, *maps)])
    spaces.append([v << (i*d) for i, block in enumerate([parity, parity, seed, seed])
                   for v in block])
    assert len(spaces) == 10

    def h(*labels):
        return rank(*(spaces[k] for k in set(labels)))

    def free(*keep):
        return [k for k in range(4) if k not in keep]

    def compare(i, j, left, right):
        return h(*free(i, j), left, right) - 3*d

    assert h(*range(4)) == 4*d
    for label in range(4, 9):
        assert h(label) == d
        assert all(h(label, *free(i)) == 4*d for i in range(4))
    for row, labels in [(1, (4, 8)), (2, (5, 8)), (2, (6, 7)), (3, (4, 6)),
                        (3, (5, 7))]:
        assert compare(0, row, *labels) == 0
    assert compare(2, 3, 5, 4) == 0
    assert compare(1, 2, 7, 4) == 0
    sizes = [h(9) + h(i) - h(i, 9) for i in range(4)]
    assert sum(sizes) == h(9)
    p, s = sizes[0], sizes[2]
    assert (p, s) == (rank(parity), rank(seed))

    def overlap(i, j, label):
        return h(9) + 3*d - h(9, label, *free(i, j)) - sum(sizes[k] for k in free(i, j))

    assert sizes[1] == p == overlap(0, 1, 4)
    assert sizes[3] == s == overlap(2, 3, 4)
    a, c, v, e = s-overlap(2, 3, 6), s-overlap(0, 2, 4), p-overlap(0, 1, 6), overlap(0, 1, 5)
    r1, r2, r3, r4 = [compare(*spec) for spec in
                      [(1, 2, 5, 6), (1, 3, 5, 8), (1, 3, 6, 7), (2, 3, 7, 8)]]
    g = r2 + r3 + r4
    j = g + 2*r3
    k = r1 + r3 + j

    def apply(matrix):
        return lambda z: apply_columns(matrix, z)

    aa, b, cc, dd, ee = defects(identity, apply(t), apply(m), seed, parity)
    assert (a, c, e) == (aa, cc, ee)
    assert rank([apply(x)(z) ^ apply(u)(w) for z, w in zip(t, x)]) <= g
    assert rank([apply(m)(z) ^ apply(u)(w) for z, w in zip(t, m)]) <= j
    assert rank([apply(t)(z) ^ w for z, w in zip(t, u)]) <= k
    assert b + dd <= j + 2*k + v
    return s, a, c, e, v, r1, r2, r3, r4


def cycle(mu):
    d = 3*(2**mu-1)
    shift = (d+1)//2
    def columns(scale, offset):
        return [1 << ((scale*i + offset) % d) for i in range(d)]

    seed = [1 << ((3 << i) % d) for i in range(mu)]
    parity = [1 << (i % d) for i in range(3, (3 << (mu-1))+1)]
    out = check(columns(1, shift), columns(1, 1), columns(2, 0),
                columns(2, -1), columns(2, -2), seed, parity)
    assert out == (mu, 0, 0, 0, 1, 0, 0, 0, 0)
    return d


def arbitrary():
    rng = Random(20261212)
    count = 0
    for d in range(2, 11):
        def operator():
            basis = [1 << j for j in range(d)]
            for _ in range(3*d):
                i, j = rng.sample(range(d), 2)
                basis[i] ^= basis[j]
            return basis

        def space():
            return operator()[:rng.randrange(d+1)]

        for _ in range(60):
            check(*(operator() for _ in range(5)), space(), space())
            count += 1
    return count


if __name__ == "__main__":
    print("Ten labels, unit defect, cycle dimensions", [cycle(i) for i in range(1, 8)])
    print("Arbitrary packed cases checked", arbitrary())
