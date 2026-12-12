"""Exact seven-cycle quotient bounds. Run with Python 3.10+ without -O."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 7


def unsigned(v):
    return min(v, tuple(-x % 7 for x in v))


def line(v):
    inv = pow(next(x for x in v if x), -1, 7)
    return tuple(x*inv % 7 for x in v)


@lru_cache(None)
def half(r):
    # Representatives modulo sign, comparing from the last coordinate.
    return tuple(v for v in product(range(7), repeat=r)
                 if next((x for x in reversed(v) if x), 0) in (1, 2, 3))


def identity(r):
    return tuple(tuple(int(i == j) for i in range(r)) for j in range(r))


def inverse(cols):
    """Rows of the inverse, or None for a singular basis."""
    r = len(cols)
    rows = [list(x+y) for x, y in zip(zip(*cols), identity(r))]
    for j in range(r):
        i = next((i for i in range(j, r) if rows[i][j]), None)
        if i is None:
            return None
        rows[j], rows[i] = rows[i], rows[j]
        u = pow(rows[j][j], -1, 7)
        rows[j] = [x*u % 7 for x in rows[j]]
        for k in range(r):
            if k != j:
                rows[k] = [(x-rows[k][j]*y) % 7 for x, y in zip(rows[k], rows[j])]
    result = [row[r:] for row in rows]
    assert tuple(tuple(dot(row, v) for v in cols) for row in result) == identity(r)
    return result


def orbit(cols):
    """All systematic unsigned unordered extra columns from this matrix."""
    r = len(cols[0])
    for base in combinations(cols, r):
        inv = inverse(base)
        if inv is None:
            continue
        rest = [tuple(dot(row, v) for row in inv) for v in cols if v not in base]
        for p in permutations(range(r)):
            for signs in product([1, -1], repeat=r-1):
                s = (1,) + signs
                yield tuple(sorted(unsigned(tuple(x[j]*z % 7 for j, z in zip(p, s)))
                                   for x in rest))


def differences(cols):
    """Nonzero ternary relation returns None, else the full ternary image."""
    D = {(0,)*len(cols[0])}
    for v in cols:
        if v in D:
            return None
        D.update({tuple((x+s*y) % 7 for x, y in zip(w, v)) for w in D for s in (-1, 1)})
    return D


def representatives(r, m):
    basis = identity(r)
    extra = sorted(unsigned(v) for v in half(r) if sum(bool(x) for x in v) >= 2)
    lines = {x: line(x) for x in extra}
    seen = set()
    for tail in combinations(extra, m-r):
        if tail in seen or len({lines[x] for x in tail}) != len(tail):
            continue
        cols = basis + tail
        images = set(orbit(cols))
        assert tail in images and not images.intersection(seen)
        seen.update(images)
        D = differences(cols)
        binary = {tuple(dot(bits, row) for row in zip(*cols))
                  for bits in product((0, 1), repeat=m)}
        assert (D is not None) == (len(binary) == 2**m)
        if D is not None:
            yield cols, [v for v in half(r) if v not in D]

    # All non-axis projective directions, three scalings each modulo sign.
    assert len(seen) == comb((7**r-1)//6-r, m-r)*3**(m-r)


# In Q[u]/(u^3+u^2-2u-1) with u = 2 cos(2 pi/7).
ONE = (1, 0, 0)
COS2 = ((2, 0, 0), (0, 1, 0), (-2, 0, 1), (1, -1, -1))
BASIS = identity(3)


def twice_cos(k):
    return COS2[min(k, 7-k)]


def mul(a, b):
    v = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    for k in (4, 3):
        v[k-1] -= v[k]
        v[k-2] += 2*v[k]
        v[k-3] += v[k]
    return tuple(v[:3])


def add(terms):
    return tuple(map(sum, zip(*terms)))


def solve(M):
    """Solve Mx=-2*1 over the real cubic field by integer elimination."""
    A = []
    for row in M:
        blocks = [mul(c, e) for c in row for e in BASIS]
        A.extend([list(v)+[b] for v, b in zip(zip(*blocks), (-2, 0, 0))])
    n = len(A)
    last = 1
    for j in range(n):
        pivot = next(i for i in range(j, n) if A[i][j])
        A[j], A[pivot] = A[pivot], A[j]
        for i in range(j+1, n):
            for k in range(j+1, n+1):
                q, rem = divmod(A[j][j]*A[i][k]-A[i][j]*A[j][k], last)
                assert rem == 0
                A[i][k] = q
        last = A[j][j]
    x = [0]*n
    for i in reversed(range(n)):
        x[i] = (Q(A[i][n])-sum(A[i][j]*x[j] for j in range(i+1, n))) / A[i][i]
    return list(zip(x[::3], x[1::3], x[2::3]))


def polynomial(x):
    return x**3+x**2-2*x-1


L = Q(12469796037174670610, 10**19)
U = L + Q(1, 10**19)
assert polynomial(L) < 0 < polynomial(U)


def lower(a):
    return sum(x*(L if x >= 0 else U)**j for j, x in enumerate(a))


def upper(a):
    return -lower([-x for x in a])


# Zero-based row indices in half(3). Only the active constraints are supplied.
SPECIAL = {
    ((0, 1, 2), (2, 1, 0), (3, 4, 3)):
        [7, 9, 11, 14, 21, 25, 46, 48, 57, 59, 64, 72, 86, 88, 96, 140,
         141, 144, 150, 152, 154, 156],
    ((0, 1, 2), (2, 1, 3), (4, 3, 2)):
        [0, 13, 16, 20, 21, 66, 71, 75, 82, 95, 112, 115, 135, 143, 150,
         160, 165, 168],
}


def exact_theta(tail, rows):
    D = differences(identity(3)+tail)
    assert D is not None
    holes = [h for h in half(3) if h not in D]
    F = [[twice_cos(dot(w, h)) for h in holes] for w in half(3)]
    assert len(holes) == len(rows)
    M = [F[i] for i in rows]
    MT = list(zip(*M))
    primal, dual = solve(M), solve(MT)
    for row in F:
        slack = add([(2, 0, 0)] + [mul(c, x) for c, x in zip(row, primal)])
        assert lower(slack) >= 0
    assert all(lower(x) >= 0 for x in dual)
    for col in MT:
        assert add(mul(c, y) for c, y in zip(col, dual)) == (-2, 0, 0)
    value = add([ONE]+primal)
    assert value == add([ONE]+dual)
    print(tail, 'theta coefficients', *value)
    return value


def classify(r):
    exceptional = {min(orbit(identity(3)+tail)): tail for tail in SPECIAL}
    found = set()
    count = 0
    for cols, holes in representatives(r, 2*r):
        count += 1
        allowed = {1, 6} if r == 2 else {2, 3, 4, 5}
        if any(all(dot(w, h) in allowed for h in holes) for w in half(r)):
            continue
        assert r == 3
        key = min(orbit(cols))
        assert key in exceptional
        found.add(exceptional[key])
    print('rank', r, 'classes', count, 'exceptions', len(found))
    assert (count, len(found)) == {2: (6, 0), 3: (568, 2)}[r]
    if r == 3:
        assert found == set(SPECIAL)


if __name__ == '__main__':
    classify(2)
    classify(3)
    v, w = [exact_theta(tail, rows) for tail, rows in SPECIAL.items()]
    assert tuple(836543*x for x in v) == (578159, 1280228, 424080)
    assert tuple(3*x for x in w) == (-9, 2, 10)
    assert Q('3.38775633621') < lower(v) < upper(v) < Q('3.38775633622')
    assert Q('3.01451350943') < lower(w) < upper(w) < Q('3.01451350944')

    # t = 7 cos(pi/7)/(1+cos(pi/7)).
    c = tuple(-Q(x, 2) for x in COS2[3])
    t = 7*upper(c)/(1+upper(c))
    t0 = 7*lower(c)/(1+lower(c))
    assert Q('3.31766720739') < t0 < t < Q('3.31766720740')
    for r, bound in enumerate([1, 7/t0, upper(v)], 1):
        assert t**(2*r-2) / 7**(r-1) <= bound
        assert 7**r*bound < Q('3.242409')**(2*r)
        assert 7**r*bound*t**(13-2*r) < 7**8
    assert 7**3*lower(v) > Q('3.242408')**6
    assert 3*7**5 > t**9
    assert Q('3.242409')**5 < 367
    assert 7**8 > Q('3.31177')**13
    assert any(holes for _, holes in representatives(2, 4))
    print('rate comparisons passed')
