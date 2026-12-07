"""Replay finite checks for the binary MI and CMI continuity proofs."""

from fractions import Fraction
from math import log, sqrt
from random import Random


def information_terms(table):
    """Return (mass, coefficient) terms for homogeneous mutual information."""
    rows = [sum(row) for row in table]
    columns = [sum(column) for column in zip(*table)]
    return [
        (sum(rows), 1),
        *((entry, 1) for row in table for entry in row),
        *((mass, -1) for mass in rows + columns),
    ]


def information(table):
    return sum(sign * mass * log(mass)
               for mass, sign in information_terms(table) if mass)


def exact_tangent_sign(p, q, r):
    """Compare products whose logs are RHS minus LHS in (4)."""
    common = sum(min(p[i][i], q[i][i]) for i in range(2))
    added = sum(map(sum, p)) - common
    removed = sum(map(sum, q)) - common
    factors = [
        (1 + r, common),
        ((1 + r) / r, added + removed),
        (Fraction(2), -removed),
    ]
    for table, side in [(p, -1), (q, 1)]:
        factors.extend((Fraction(mass), side * sign * mass)
                       for mass, sign in information_terms(table) if mass)
    ratio = Fraction(1)
    for base, exponent in factors:
        ratio *= base ** exponent
    return (ratio > 1) - (ratio < 1)


def compositions(total, slots):
    if slots == 1:
        yield (total,)
        return
    for head in range(total + 1):
        for tail in compositions(total - head, slots - 1):
            yield (head, *tail)


def check_tangents():
    radii = [Fraction(1, 8), Fraction(1, 3), Fraction(1, 2),
             Fraction(3, 4), Fraction(9, 10)]
    checks = 0
    for q_mass in range(9):
        for x, a, b, y in compositions(q_mass, 4):
            q = ((x, a), (b, y))
            for u in range(6):
                for v in range(6):
                    p = ((u, 0), (0, v))
                    for r in radii:
                        assert exact_tangent_sign(p, q, r) >= 0, (p, q, r)
                        checks += 1
    for r in radii:
        m = 2 * r.denominator
        e = 2 * r.numerator
        assert exact_tangent_sign(((m, 0), (0, e)), ((m, 0), (0, 0)), r) == 0
        p = ((m // 2, 0), (0, m // 2))
        q = ((m // 2, e // 2), (e // 2, m // 2))
        assert exact_tangent_sign(p, q, r) == 0
        checks += 2
    return checks


def binary_modulus(radius):
    if radius == 0:
        return 0.0
    if radius >= sqrt(2) - 1:
        return log(2)
    t = radius / 2
    lo, hi = 0.0, 0.5
    for _ in range(54):
        b = (lo + hi) / 2
        if b**3 + (t - 1) * b**2 - t * b + t / 2 > 0:
            lo = b
        else:
            hi = b
    p = (lo + hi) / 2 + t
    high_information = ((1 - p, 0), (0, p))
    low_information = ((1 - p, t), (t, p - radius))
    return information(high_information) - information(low_information)


def check_mi_grid():
    checks = 0
    for denominator in (5, 10, 16):
        bounds = [binary_modulus(i / denominator) for i in range(denominator + 1)]
        for x, a, b, y in compositions(denominator, 4):
            q_info = information(((x, a), (b, y)))
            for v in range(denominator + 1):
                u = denominator - v
                distance = max(u - x, 0) + max(v - y, 0)
                difference = (information(((u, 0), (0, v))) - q_info) / denominator
                assert difference <= bounds[distance] + 2e-13
                checks += 1
    return checks


def overlap(p, q):
    return sum(min(a, b) for p_row, q_row in zip(p, q) for a, b in zip(p_row, q_row))


def compress(p, q):
    d, columns = len(p), len(p[0])
    p_diag = [[sum(p[i]) if i == j else 0 for j in range(d)] for i in range(d)]
    q_reduced = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    for column in range(columns):
        common = [min(p[i][column], q[i][column]) for i in range(d)]
        mass = sum(common)
        split = [Fraction(c, mass) for c in common] if mass else [1] + [0] * (d - 1)
        for i in range(d):
            q_reduced[i][i] += common[i]
            for j in range(d):
                q_reduced[i][j] += (q[i][column] - common[i]) * split[j]
    return p_diag, q_reduced


def check_compression():
    rng = Random(20261206)
    checks = 0
    for d, columns in [(2, 2), (2, 7), (3, 5), (4, 9)]:
        for _ in range(300):
            p, q = [[[rng.randrange(5) for _ in range(columns)] for _ in range(d)]
                    for _ in range(2)]
            reduced_p, reduced_q = compress(p, q)
            assert [sum(row) for row in p] == [sum(row) for row in reduced_p]
            assert [sum(row) for row in q] == [sum(row) for row in reduced_q]
            assert overlap(reduced_p, reduced_q) >= overlap(p, q)
            assert (information(reduced_p) - information(reduced_q)
                    >= information(p) - information(q) - 2e-12)
            checks += 1
    return checks


if __name__ == "__main__":
    print(f"Exact rational block tangent checks: {check_tangents():,}")
    print(f"Binary MI grid comparisons (floating point): {check_mi_grid():,}")
    print(f"Compression checks (exact mass and overlap, floating-point entropy): "
          f"{check_compression():,}")
