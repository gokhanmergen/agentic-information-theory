"""Exact finite checks for the successive list-recovery converse and construction."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb


def likelihoods():
    # Two 2-bit rows, two 3-bit blocks. The second row depends on the first.
    # Each noise is uniform on the three possible one-bit errors.
    samples = []
    for a, b, e, h in product(range(4), range(4), (1, 2, 4), (1, 2, 4)):
        if a & b:
            continue
        w = int((e <= h) ^ (a == 1))
        samples.append(((a, b), (a ^ (b << 1) ^ e, (a << 1) ^ b ^ h), w))

    def prob(test, given):
        space = [s for s in samples if given(s)]
        return Q(sum(map(test, space)), len(space))

    def symbol(x, j, i):
        return (x[j] >> i) & 1

    checks = 0
    # Products over samples compare sums of information densities exactly.
    information = Q(1)
    auxiliary = Q(1)
    for x, y, w in samples:
        auxiliary /= prob(lambda s: s[2] == w, lambda s: True)
        for i in range(2):
            def observed(s):
                return s[1][i] == y[i]

            def prior(j):
                return lambda s: s[2] == w and s[0][:j] == x[:j]

            full = prob(observed, prior(2))
            base = prob(observed, prior(0))
            information *= full * 3
            chain = Q(1)
            for j in range(2):
                def match(s):
                    return symbol(s[0], j, i) == symbol(x, j, i)

                cell = prob(match, prior(j))
                posterior = prob(match, lambda s: prior(j)(s) and observed(s))
                local = prob(observed, lambda s: prior(j)(s) and match(s))
                assert posterior / cell == local / prob(observed, prior(j))
                chain *= prob(observed, prior(j + 1)) / prob(observed, prior(j))
                checks += 1
            assert chain == full / base == Q(8, comb(3, 1)) * (3 * full) / (8 * base)
    assert 1 < information <= auxiliary
    return checks


def attacks():
    # p=1/8, cost in eighths, zero marks an infinite threshold.
    checks = 0
    for items in combinations_with_replacement(product((0, 1, 2, 4), (1, 3, 7)), 5):
        finite = [(t, z) for t, z in items if t]
        best = max(
            sum(z * bit for bit, (t, z) in zip(bits, finite))
            for bits in product(range(2), repeat=len(finite))
            if sum(t * bit for bit, (t, z) in zip(bits, finite)) <= len(items)
        )
        assert best + max(z for _, z in items) >= sum(Q(z, t) for t, z in finite)
        checks += 1
    return checks


def staircases():
    # General decreasing capacity profile, with integer cumulative capacities.
    cap = {1: 10, 2: 7, 3: 2, 4: 0}
    weights = {t: 1 - Q(1, t) for t in cap}

    def right_sum(grid):
        x = [0] + [cap[t] for t in grid]
        return sum((x[i + 1] - x[i]) * weights[t] for i, t in enumerate(grid))

    checks = 0
    for depth in range(1, 5):
        grids = list(combinations_with_replacement(reversed(cap), depth))
        optimum = max(map(right_sum, grids))
        for grid in grids:
            for mass in product(range(7), repeat=depth):
                # Grid level 4 stands for infinity, restored to weight one.
                error = max(0, max(sum(mass[:i + 1]) - cap[t] for i, t in enumerate(grid)))
                value = sum(z * (1 if t == 4 else weights[t]) for z, t in zip(mass, grid))
                assert value <= right_sum(grid) + error <= optimum + error
                checks += 1
    return checks


def kernel(rows, prime):
    """Basis for a matrix null space by modular row reduction."""
    width = len(rows[0])
    pivots = []
    for j in range(width):
        i = len(pivots)
        k = next((r for r in range(i, len(rows)) if rows[r][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        inv = pow(rows[i][j], -1, prime)
        rows[i] = [v * inv % prime for v in rows[i]]
        for h, row in enumerate(rows):
            if h != i and row[j]:
                rows[h] = [(v - row[j] * u) % prime for v, u in zip(row, rows[i])]
        pivots.append(j)
    basis = []
    for free in set(range(width)) - set(pivots):
        vec = [0] * width
        vec[free] = 1
        for row, col in zip(rows, pivots):
            vec[col] = -row[free] % prime
        basis.append(vec)
    return basis


def folded():
    # F_41, five bundles of eight, degree < 3, two choices per list.
    q, gamma, n, fold, k, w, ell = 41, 6, 5, 8, 3, 3, 2
    points = [pow(gamma, i, q) for i in range(n * fold)]
    assert len(set(points)) == n * fold
    windows = fold - w + 1
    d = n * ell * windows // (w + 1)
    assert 4 * windows > d + k

    def bundle(poly, i):
        a, b, c = poly
        return tuple((a + x * (b + c * x)) % q for x in points[i * fold:(i + 1) * fold])

    planted = [(1, 2, 3), (5, 7, 11)]
    lists = [[bundle(poly, i) for poly in planted] for i in range(n)]
    lists[0][0] = (0,) * fold
    lists[1][1] = (1,) * fold
    rows = []
    for i, choices in enumerate(lists):
        for values in choices:
            for j in range(windows):
                x = points[i * fold + j]
                rows.append([v * pow(x, l, q) % q
                             for v in (1,) + values[j:j + w] for l in range(d + 1)])
    vec = kernel(rows, q)[0]
    # Evaluate the identity as coefficients. Column 0 is its inhomogeneous term.
    equations = [[0] * (k + 1) for _ in range(d + k)]
    for l in range(d + 1):
        equations[l][0] = vec[l]
        for r in range(k):
            equations[l + r][1 + r] = sum(
                vec[(h + 1) * (d + 1) + l] * pow(gamma, r * h, q)
                for h in range(w)) % q
    survivors = []
    size = 0
    for poly in product(range(q), repeat=k):
        identity = all((a + b * poly[0] + c * poly[1] + e * poly[2]) % q == 0
                       for a, b, c, e in equations)
        size += identity
        if sum(bundle(poly, i) in lists[i] for i in range(n)) >= 4:
            assert identity
            survivors.append(poly)
    dim = next(r for r in range(w) if size == q ** r)
    assert set(planted) <= set(survivors)
    assert len(survivors) <= (ell / (Q(4, n) - Q(k, fold * n))) ** dim
    return q ** k, dim, len(survivors)


if __name__ == "__main__":
    print("Likelihood checks", likelihoods())
    print("Attack instances", attacks())
    print("Staircases", staircases())
    print("Folded polynomials, dimension, survivors", folded())
