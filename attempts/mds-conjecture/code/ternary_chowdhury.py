"""Exact checks for the ternary rank obstruction. Python 3.9+, no packages."""
from itertools import combinations
from random import Random


def field(h, reduction):
    """Elements are ternary coefficient strings, low coefficient first."""
    q = 3**h

    def plus(a, b):
        return sum((a // 3**j + b // 3**j) % 3 * 3**j for j in range(h))

    add = [[plus(a, b) for b in range(q)] for a in range(q)]
    neg = [add[a][a] for a in range(q)]

    def times(a, b):
        c = 0
        while b:
            for _ in range(b % 3):
                c = add[c][a]
            b //= 3
            t = a * 3
            a = t % q
            for _ in range(t // q):
                a = add[a][reduction]
        return c

    mul = [[times(a, b) for b in range(q)] for a in range(q)]
    inv = [None] + [row.index(1) for row in mul[1:]]  # checks irreducibility
    return add, neg, mul, inv


def check(q, r, e, infinity, special=False):
    # x^2 = -1, x^3 = x+1, x^4 = 1-x respectively.
    add, neg, mul, inv = field(*{9: (2, 2), 27: (3, 4), 81: (4, 7)}[q])
    m = 2*r + e - 1
    X = tuple(range(int(special), int(special) + m - int(infinity)))
    assert len(X) <= q and max(X) < q
    diff = [[add[a][neg[b]] for b in range(q)] for a in range(q)]

    def product(values):
        v = 1
        for a in values:
            v = mul[v][a]
        return v

    def power(x, j):
        return product([x]*j)

    def derivative(B, x):
        return product(diff[x][y] for y in B if y != x)

    weights = {x: inv[derivative(X, x)] for x in X}

    def vand(B):
        return product(diff[y][x] for x, y in combinations(B, 2))

    def coefficient(B):
        # Return lambda times Vandermonde^e. The special instance has P=x^8-1.
        g = 0
        for x in B:
            w = inv[derivative(B, x)]
            if special:
                w = mul[w][power(x, 2)]
            g = add[g][mul[x if special else power(x, 2)][power(w, 3)]]
        if special:
            g = mul[g][product(B)]
        return product([g, power(vand(B), 2), product(weights[x] for x in B)])

    small = q == 9
    rng = Random(81)
    sets = combinations(X, r-1) if small else (rng.sample(X, r-1) for _ in range(32))
    count = 0
    support = set()
    for S in sets:
        values = {}
        for x in X:
            if x in S:
                continue
            B = tuple(sorted((*S, x)))
            values[x] = coefficient(B)
            if values[x]:
                support.add(B)
        for j in range(e+1):
            moment = 0
            for x, v in values.items():
                moment = add[moment][mul[v][power(x, j)]]
            assert moment == 0
            count += 1
        if small:
            # Reconstruct the matrix columns directly, including infinity (-1).
            for U in combinations(tuple(values) + ((-1,) if infinity else ()), e):
                total = 0
                for x, v in values.items():
                    B = tuple(sorted((*S, x)))
                    lam = mul[v][inv[power(vand(B), e)]]
                    dets = (mul[power(2, r)][vand(B)] if u == -1 else vand((u,) + B) for u in U)
                    total = add[total][mul[lam][product(dets)]]
                assert total == 0
                count += 1
    assert support
    print(q, r+1, e, infinity, special, count, len(support))


def check_83():
    # Work simultaneously at all primitive 83rd roots, modulo 1+z+...+z^82.
    # A vector stores coefficients modulo z^83-1. Constant vectors represent 0.
    n = 83
    zero = (0,) * n
    one = (1,) + zero[1:]

    def shift(a, j):
        j %= n
        return a[-j:] + a[:-j]

    def plus(a, b):
        return tuple((x+y) % 3 for x, y in zip(a, b))

    def difference(a, i, j):
        return tuple((x-y) % 3 for x, y in zip(shift(a, i), shift(a, j)))

    def times(a, b):
        c = [0] * (2*n)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i+j] += x*y
        return tuple((c[j]+c[j+n]) % 3 for j in range(n))

    def reciprocal(i, j):
        # (1-t) sum_a a t^a = -83 modulo the cyclotomic polynomial.
        v = tuple((a * pow(j-i, -1, n)) % n % 3 for a in range(n))
        v = shift(v, -i)
        assert len(set(plus(difference(v, i, j), (2,) + zero[1:]))) == 1
        return v

    # P=x^83-1, A=x^27. S consists of z^0,...,z^27.
    S = range(28)
    ds = {}
    delta = one
    for i in S:
        w = shift(one, 27*i)
        for j in S:
            if j != i:
                w = times(w, reciprocal(i, j))
            if j < i:
                delta = difference(delta, i, j)
        ds[i] = w
    values = []
    for b in range(28, n):
        g = zero
        v = delta
        w = shift(one, 27*b)
        for i in S:
            v = difference(v, b, i)
            w = times(w, reciprocal(b, i))
        for i in range(28+1):
            a = w if i == 28 else times(ds[i], reciprocal(i, b))
            cube = tuple(a[(28*j) % n] for j in range(n))  # 3*28 = 1 mod 83
            g = plus(g, shift(cube, b if i == 28 else i))
        # product(B) from g and another product(B) from 1/P', up to sign.
        values.append(shift(times(times(v, v), g), 2*(sum(S)+b)))
    for j in range(27):
        total = zero
        for b, f in enumerate(values, 28):
            total = plus(total, shift(f, j*b))
        assert len(set(total)) == 1
    seen = sum(len(set(f)) > 1 for f in values)
    assert seen
    print("83 roots, k=30, e=26: 27 moments,", seen, "nonzero residues")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("q k e infinity special checks nonzero_rows_seen")
    check(9, 4, 1, False, True)
    check(9, 5, 0, False)
    check(9, 5, 1, True)
    check(27, 11, 6, False)
    check(81, 29, 24, False)
    check(81, 29, 25, True)
    check_83()
