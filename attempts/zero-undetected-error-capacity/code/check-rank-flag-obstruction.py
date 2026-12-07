#!/usr/bin/env python3
"""Replay finite checks for the pentagon rank gap and the cyclic rank bound."""

from fractions import Fraction
from itertools import product
from random import Random


def rank_mod(matrix, prime):
    """Rank by row elimination over a prime field."""
    rows = [list(row) for row in matrix]
    pivot_row = 0
    for column in range(len(rows[0])):
        pivot = next(
            (i for i in range(pivot_row, len(rows)) if rows[i][column] % prime),
            None,
        )
        if pivot is None:
            continue
        rows[pivot_row], rows[pivot] = rows[pivot], rows[pivot_row]
        inverse = pow(rows[pivot_row][column], -1, prime)
        for i in range(pivot_row + 1, len(rows)):
            scale = rows[i][column] * inverse % prime
            if scale:
                for j in range(column, len(rows[i])):
                    rows[i][j] = (rows[i][j] - scale * rows[pivot_row][j]) % prime
        pivot_row += 1
        if pivot_row == len(rows):
            break
    return pivot_row


def cyclic_order_exists(owners, omitted):
    q = len(owners)
    predecessors = {row: set() for row in range(q) if row != omitted}
    for column, owner in enumerate(owners):
        if owner is None:
            continue
        assert owner != omitted
        other = (column - 1) % q if owner == column else column
        if other != omitted:
            predecessors[owner].add(other)

    while predecessors:
        first = next((row for row, before in predecessors.items() if not before), None)
        if first is None:
            return False
        del predecessors[first]
        for before in predecessors.values():
            before.discard(first)
    return True


def check_ownership_orders(q):
    choices = [(None, y, (y - 1) % q) for y in range(q)]
    checked = 0
    for owners in product(*choices):
        for omitted in range(q):
            if omitted not in owners:
                assert cyclic_order_exists(owners, omitted)
                checked += 1
    return checked


def check_column_allocations(q, resolution):
    """Use exact joint masses for the omitted-row and column-owner events."""
    choices = [
        (Fraction(a, resolution), Fraction(b, resolution))
        for a in range(resolution + 1)
        for b in range(resolution + 1 - a)
    ]
    checked = 0
    for columns in product(choices, repeat=q):
        spare = [1 - max(columns[i][0], columns[(i + 1) % q][1]) for i in range(q)]
        spare_total = sum(spare)
        if spare_total < 1:
            continue
        omission = [amount / spare_total for amount in spare]
        for a, (need_a, need_b) in enumerate(columns):
            b = (a - 1) % q
            assign_a = min(need_a, omission[b])
            assign_b = min(need_b, omission[a])
            remainder_a = need_a - assign_a
            remainder_b = need_b - assign_b
            available = 1 - omission[a] - omission[b]
            assert remainder_a + remainder_b <= available
            masses = []
            for omitted, probability in enumerate(omission):
                if omitted == a:
                    mass_a, mass_b = 0, assign_b
                elif omitted == b:
                    mass_a, mass_b = assign_a, 0
                elif available:
                    mass_a = probability * remainder_a / available
                    mass_b = probability * remainder_b / available
                else:
                    mass_a, mass_b = 0, 0
                assert 0 <= mass_a and 0 <= mass_b and mass_a + mass_b <= probability
                masses.append((mass_a, mass_b))
            assert sum(mass[0] for mass in masses) == need_a
            assert sum(mass[1] for mass in masses) == need_b
            checked += 1
    return checked


def check_odd_cycle_blocks(rng):
    checked = 0
    for prime in (2, 3, 5, 7):
        for q in (5, 7, 9):
            for width in (1, 2, 3, 4):
                for _ in range(24):
                    size = q * width
                    matrix = [
                        [
                            rng.randrange(prime)
                            if (i // width - j // width) % q in (0, 1, q - 1)
                            else 0
                            for j in range(size)
                        ]
                        for i in range(size)
                    ]
                    diag = [
                        [
                            row[start:start + width]
                            for row in matrix[start:start + width]
                        ]
                        for start in range(0, size, width)
                    ]
                    assert sum(rank_mod(block, prime) for block in diag) <= 2 * rank_mod(
                        matrix, prime
                    )
                    checked += 1

            # Adjacent clique incidence attains equality with rank-two diagonal blocks.
            incidences = [
                (vertex, edge)
                for vertex in range(q)
                for edge in (vertex, (vertex - 1) % q)
            ]
            clique_matrix = [[int(e == f) for _, f in incidences] for _, e in incidences]
            assert rank_mod(clique_matrix, prime) == q
            checked += 1
    return checked


def check_pentagon_tensor_weights(rng):
    words = list(product(range(5), repeat=2))
    eta = Fraction(1, 60)
    weight = ((1 - eta) / 2 + eta / 5, eta / 5)
    products = [weight[0] ** (2 - d) * weight[1] ** d for d in range(3)]

    motions = [
        [
            sum(x != y for x, y in zip(row, column))
            if all((x - y) % 5 in (0, 1, 4) for x, y in zip(row, column))
            else None
            for column in words
        ]
        for row in words
    ]
    checked = 0
    for prime in (2, 3, 5, 7):
        for sparsity in (1, 2, 4, 8):
            for _ in range(48):
                matrix = [
                    [
                        rng.randrange(prime) if d is not None and rng.randrange(sparsity) == 0
                        else 0
                        for d in row
                    ]
                    for row in motions
                ]
                total = sum(
                    max((products[d] for d, entry in zip(motion, row) if entry), default=0)
                    for motion, row in zip(motions, matrix)
                )
                assert total <= rank_mod(matrix, prime)
                checked += 1
    return checked


def check_equal_crossover_certificates():
    checked = 0
    for q in range(3, 21):
        for numerator in range(1, 51):
            delta = Fraction(numerator, 100)
            d = min(1 - delta, Fraction(q - 1, q))
            assert d >= Fraction(1, 2) and q * d <= q - 1
            if q * delta <= 1:
                rank_mass = 1 - q * delta
                diag, shift = (q - 1) * delta, delta
                assert rank_mass + diag == 1 - delta
                assert diag / delta == q * d
                assert shift / delta == q * (1 - d)
                if rank_mass:
                    assert (q - 1) * rank_mass / rank_mass == q * d
            else:
                assert q * (1 - delta) == q * d
                assert q * delta == q * (1 - d)
            checked += 1
    return checked


def main():
    assert 99**198 * 4 > 2**14 * 40**198 * 60**2 * 5**101
    rng = Random(20261207)
    orders = sum(check_ownership_orders(q) for q in range(3, 8))
    allocations = sum(check_column_allocations(q, grid) for q, grid in ((3, 4), (4, 3), (5, 2)))
    blocks = check_odd_cycle_blocks(rng)
    tensor = check_pentagon_tensor_weights(rng)
    crossovers = check_equal_crossover_certificates()
    print(f"Gap comparison: 1, ownership orders: {orders}, column allocations: {allocations}")
    print(f"Odd-cycle block ranks: {blocks}, pentagon tensor ranks: {tensor}, symmetric splits: {crossovers}")


if __name__ == "__main__":
    main()
