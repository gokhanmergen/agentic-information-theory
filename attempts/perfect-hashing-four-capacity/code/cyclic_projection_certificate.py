"""Verify perfect-hashing rate bounds from the integer projection tables."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, log2, prod
from pathlib import Path
import sys


def read_counts(path, size):
    counts = list(map(int, Path(path).read_text().split()))
    assert len(counts) == size and min(counts) >= 0
    assert sum(counts) == 26022610843376
    return counts


def projection_table(new):
    # Transpose from one three-bit label per message to one pattern per bit.
    local = {}
    marginal = [0] * 64
    for index, count in enumerate(new):
        labels = [(index >> shift) & 7 for shift in (0, 3, 6)]
        bits = tuple(sum(((v >> j) & 1) << i for i, v in enumerate(labels))
                     for j in range(3))
        local[bits] = count
        marginal[sum((v & 3) << (2*i) for i, v in enumerate(labels))] += count
    return local, marginal


def transfer_matrix(local):
    patterns = range(8)
    paired = {(c, d): sum(local[i, j, c] * local[j, i, d]
                          for i, j in product(patterns, repeat=2))
              for c, d in product(patterns, repeat=2)}
    triangle = {(i, j, k): paired[i, i ^ j] * paired[j, j ^ k] * paired[k, k ^ i]
                for i, j, k in product(patterns, repeat=3)}
    matrix = [[sum(triangle[x ^ y, z, x ^ z] for z in patterns)
               for y in patterns] for x in patterns]
    return matrix, sum(paired.values())


def count_cycle_failures(matrix):
    patterns = range(8)
    power = matrix
    for _ in range(4):
        power = [[sum(power[x][z] * matrix[z][y] for z in patterns)
                  for y in patterns] for x in patterns]
    failures = sum(power[x][x] for x in patterns)
    # A second contraction sums over all five shared patterns directly.
    assert failures == sum(prod(matrix[q[i-1]][q[i]] for i in range(5))
                           for q in product(patterns, repeat=5))
    return failures


def check_lower(failures):
    f = Fraction(failures, 2**1380)
    previous = Fraction(10528405489221798101293312, 2**96)
    assert f < previous**15
    assert f**906 * 2**175039 < 1
    assert Fraction(175039, 906 * 3780) > Fraction(511110527, 10**10)
    g = 2**280 * Fraction(47, 512)**120
    assert g**3 < f**2
    print(f"1,260-coordinate rate (display only): {(1380-log2(failures))/3780:.15f}")


def check_replacement(old_failures, new_failures):
    # Exact comparisons against 351044/(1817*3780) bits per channel use.
    p, q = 351044, 1817
    threshold = 1 << (1380 * q - p)
    assert new_failures ** q < threshold < old_failures ** q
    f = Fraction(new_failures, 2**1380)
    assert (2**280 * Fraction(47, 512)**120)**3 < f**2
    print(f"Replacement rate (display only): {(1380-log2(new_failures))/3780:.15f}")
    print("Exact strict improvement and affine-plane comparison passed")


def check_upper():
    # H(a/b) < c/b, with H in bits for the quaternary Hamming ball.
    def entropy_below(a, b, c):
        return b**b * 3**a < 2**c * a**a * (b-a)**(b-a)

    x = Fraction(1301, 100000)
    d = Fraction(48943, 100000)
    target = Fraction(12077, 100000)
    assert entropy_below(1301, 100000, 12077)
    upper_gamma = Fraction(7237, 100000)
    lhs = Fraction(3, 2) - d - 2 * upper_gamma
    assert lhs > 0 and lhs**2 < 3*d*(1-d)
    assert entropy_below(7237, 100000, 48943)
    assert d*(1-x)/4 < target


def check_finite_planes():
    # Exhaust all multisets of up to four dual planes at k=3 and three at k=4.
    checked = 0
    for k, limit in [(3, 4), (4, 3)]:
        planes = sorted({tuple(sorted((h, j, h ^ j)))
                         for h, j in combinations(range(1, 2**k), 2)})
        for n in range(1, limit + 1):
            for family in combinations_with_replacement(planes, n):
                generators = set().union(*family)
                reached = {0}
                radius = 0
                while len(reached) < 2**k:
                    expanded = reached | {x ^ h for x in reached for h in generators}
                    if expanded == reached:
                        break
                    reached = expanded
                    radius += 1
                if len(reached) < 2**k:
                    continue
                smallest = min(sum(all((r & h).bit_count() % 2 == 0 for h in plane)
                                   for plane in family) for r in range(1, 2**k))
                assert 4*smallest <= n-radius
                assert 2**k <= sum(comb(n, i)*3**i for i in range(radius+1))
                checked += 1
    print(f"{checked:,} spanning plane multisets passed")


if __name__ == "__main__":
    old = read_counts(sys.argv[1], 64)
    new = read_counts(sys.argv[2], 512)
    local, marginal = projection_table(new)
    assert marginal == old
    matrix, paired_sum = transfer_matrix(local)
    assert paired_sum == 10528405489221798101293312
    failures = count_cycle_failures(matrix)
    check_lower(failures)
    if len(sys.argv) == 4:
        alternate, _ = projection_table(read_counts(sys.argv[3], 512))
        alternate_matrix, _ = transfer_matrix(alternate)
        check_replacement(failures, count_cycle_failures(alternate_matrix))
    check_upper()
    check_finite_planes()
    print("Exact rate comparisons passed")
