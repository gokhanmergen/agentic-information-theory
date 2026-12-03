#!/usr/bin/env python3
"""Exact verification of Table II for prime-order Paley graphs through 101."""
from fractions import Fraction
from math import isqrt

# Order, independence number, q/alpha² truncated (rounded down) to four decimals,
# sqrt(q)/alpha rounded to nearest at four decimals.
TABLE = [
    (5, 2, "1.2500", "1.1180"),
    (13, 3, "1.4444", "1.2019"),
    (17, 3, "1.8888", "1.3744"),
    (29, 4, "1.8125", "1.3463"),
    (37, 4, "2.3125", "1.5207"),
    (41, 5, "1.6400", "1.2806"),
    (53, 5, "2.1200", "1.4560"),
    (61, 5, "2.4400", "1.5620"),
    (73, 5, "2.9200", "1.7088"),
    (89, 5, "3.5600", "1.8868"),
    (97, 6, "2.6944", "1.6415"),
    (101, 5, "4.0400", "2.0100"),
]


def contains_independent_set(q: int, size: int) -> bool:
    """Decide existence by room-pruned exhaustive enumeration of increasing tuples."""
    residues = {a * a % q for a in range(1, q)}
    # Translation lets us place one element at zero. Each bit set below represents
    # another vertex, distinct and nonadjacent to its row's vertex.
    compatible = [
        sum(1 << w for w in range(q) if v != w and (v - w) % q not in residues)
        for v in range(q)
    ]

    def search(candidates: int, remaining: int) -> bool:
        if remaining == 0:
            return True
        while candidates.bit_count() >= remaining:
            choose = candidates & -candidates
            candidates ^= choose
            v = choose.bit_length() - 1
            if search(candidates & compatible[v], remaining - 1):
                return True
        return False

    return search(compatible[0], size - 1)


def main() -> None:
    primes = [q for q in range(5, 102, 4) if all(q % d for d in range(2, isqrt(q) + 1))]
    if primes != [row[0] for row in TABLE]:
        raise ValueError("table does not cover the specified primes")
    half_unit = Fraction(1, 20000)
    for q, alpha, ratio, root_ratio in TABLE:
        if not contains_independent_set(q, alpha) or contains_independent_set(q, alpha + 1):
            raise ValueError(f"incorrect independence number for q={q}")
        square_ratio = Fraction(q, alpha**2)
        # Printed lower bounds must not exceed the exact ratio (outward rounding).
        if not Fraction(ratio) <= square_ratio < Fraction(ratio) + Fraction(1, 10000):
            raise ValueError(f"incorrect q/alpha² truncation for q={q}")
        center = Fraction(root_ratio)
        if not (center - half_unit) ** 2 < square_ratio < (center + half_unit) ** 2:
            raise ValueError(f"incorrect sqrt(q)/alpha rounding for q={q}")
        print(f"q={q:3d}, alpha={alpha}: exact ratio {square_ratio}")
    if Fraction(101, 5**2) != Fraction("4.04"):
        raise ValueError("incorrect P101 constant")


if __name__ == "__main__":
    main()
