from functools import lru_cache
from itertools import product
from math import gcd, isqrt

basis = (1, 2, 3, 6)

def add(*terms):
    return tuple(sum(term[i] for term in terms) for i in range(4))

def neg(a):
    return tuple(-x for x in a)

def mul(a, b):
    result = [0] * 4
    for x, i in zip(a, basis):
        for y, j in zip(b, basis):
            common = gcd(i, j)
            result[basis.index((i // common) * (j // common))] += x * y * common
    return tuple(result)

def root(z):
    for i, k in enumerate(basis):
        if z % k == 0 and isqrt(z // k)**2 == z // k:
            result = [0] * 4
            result[i] = isqrt(z // k)
            return tuple(result)
    raise AssertionError(z)

scale = 10**12
bounds = tuple(isqrt(k*scale**2) for k in basis)

def certify_nonnegative(a):
    if not any(a):
        return 0
    lower = sum(x * (l + (x < 0 and k != 1)) for x, l, k in zip(a, bounds, basis))
    assert lower > 0, a
    return 1

sets = range(1, 16)
cells = tuple(product(range(4), repeat=2))
e0 = ((0, 0, 1), (1, 1, 1), (2, 2, 2))
e1 = ((0, 1, 1), (1, 0, 1), (3, 3, 2))
cross = tuple((x, y) for x, y in cells if (x < 2) != (y < 2))
summaries = {}
for A, B in product(range(16), repeat=2):
    def inside(x, y):
        return ((A >> x) & (B >> y) & 1) > 0
    z0, z1 = (sum(w for x, y, w in group if inside(x, y)) for group in (e0, e1))
    cross_count = sum(inside(x, y) for x, y in cross)
    summaries[A, B] = z0, z1, (z0+z1, cross_count, 0, 0)

nstrict = 0
for A, Ap, B, Bp in product(sets, repeat=4):
    l0, l1, _ = summaries[A, B]
    r0, r1, _ = summaries[Ap, Bp]
    k = summaries[A & Ap, B & Bp][2][1]
    matched = add(root(l0*r0), root(l1*r1), (0, k, 0, 0))
    crossed_squared = mul(summaries[A, Bp][2], summaries[Ap, B][2])
    nstrict += certify_nonnegative(add(crossed_squared, neg(mul(matched, matched))))
print(15**4, nstrict, 15**4-nstrict)
