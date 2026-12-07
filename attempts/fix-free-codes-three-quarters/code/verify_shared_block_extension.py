"""Exact checks for two fix-free layers with a shared end block."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def words(q, length):
    return ("".join(w) for w in product("012"[:q], repeat=length))


def avoid(word, code):
    return all(not word.startswith(c) and not word.endswith(c) for c in code)


def verify_fix_free(code):
    code = set(code)
    for word in code:
        for length in range(1, len(word)):
            assert word[:length] not in code and word[-length:] not in code


def row_column_order(cells, common):
    """Fill each common block's row and column, using its diagonal first."""
    used = set()
    for block in common:
        yield from cells[block, block]
        outgoing = [
            word for (row, column), entries in cells.items()
            if row == block and column != block and column not in used
            for word in entries
        ]
        incoming = [
            word for (row, column), entries in cells.items()
            if column == block and row != block and row not in used
            for word in entries
        ]
        for left, right in zip(outgoing, incoming, strict=True):
            yield left
            yield right
        used.add(block)
    for (row, column), entries in cells.items():
        if row not in used and column not in used:
            yield from entries


def choose_two_by_two(cells, size):
    diagonal = cells["0", "0"] + cells["1", "1"]
    off_diagonal = [cells["0", "1"], cells["1", "0"]]
    smaller, larger = sorted(off_diagonal, key=len)
    pairs = min(size // 2, len(smaller))
    diagonal_count = min(size - 2 * pairs, len(diagonal))
    extra = size - 2 * pairs - diagonal_count
    return diagonal[:diagonal_count] + smaller[:pairs] + larger[:pairs + extra]


def actual_checks(q, code, k, b):
    longest = 2 * k - b
    p = sum((Fraction(1, q ** len(c)) for c in code), Fraction(0))
    tau = Fraction(3, 4) - p
    cells = defaultdict(list)
    for word in words(q, k):
        if avoid(word, code):
            cells[word[:b], word[-b:]].append(word)
    eligible = [word for entries in cells.values() for word in entries]

    if q == 2 and b == 1 and p < Fraction(1, 2):
        order = None
    elif p < Fraction(1, 2):
        rows = {row for row, _ in cells}
        columns = {column for _, column in cells}
        order = list(row_column_order(cells, sorted(rows & columns)))
        assert len(order) == len(set(order)) and set(order) == set(eligible)
    else:
        order = eligible

    candidates = [word for word in words(q, longest) if avoid(word, code)]
    checked = 0
    for size in range(min(len(eligible), int(tau * q**k)) + 1):
        selected = (choose_two_by_two(cells, size) if order is None else order[:size])
        chosen = set(selected)
        assert len(chosen) == len(selected) == size
        rows = Counter(word[:b] for word in chosen)
        columns = Counter(word[-b:] for word in chosen)
        overlap = sum(rows[key] * columns[key] for key in rows)
        direct_overlap = sum(
            word[:k] in chosen and word[-k:] in chosen for word in candidates
        )
        available = sum(
            word[:k] not in chosen and word[-k:] not in chosen for word in candidates
        )
        assert overlap == direct_overlap
        a = Fraction(size, q**k)
        u = 1 - p
        assert Fraction(available, q**longest) == u**2 - 2*u*a + Fraction(overlap, q**longest)
        assert Fraction(available, q**longest) >= tau - a
        checked += 1
    return checked


def integer_checks():
    checked = 0
    for symbols in range(4, 29):
        for count in range(symbols // 2 + 1, symbols):
            for common in range(2 * count - symbols, count + 1):
                for multiplicity in (1, 2, 3):
                    mass_denominator = multiplicity * symbols**2
                    target = Fraction(2 * count - symbols, 2 * symbols)
                    completed = 0
                    for size in range(multiplicity * count**2 + 1):
                        while (completed < common and size >= multiplicity * (
                            2 * count * (completed + 1) - (completed + 1)**2
                        )):
                            completed += 1
                        numerator = completed * (count * multiplicity)**2
                        if completed < common:
                            partial = size - multiplicity * (2 * count * completed - completed**2)
                            if partial <= multiplicity:
                                first = second = partial
                            else:
                                first = (partial + multiplicity) // 2
                                second = partial + multiplicity - first
                            assert max(first, second) <= (count - completed) * multiplicity
                            numerator += (
                                (completed * multiplicity + first)
                                * (completed * multiplicity + second)
                            )
                        # Cross-multiply J >= 2*target*a - target**2.
                        scale = multiplicity**2 * symbols**3
                        assert (
                            numerator * target.denominator**2 * mass_denominator
                            >= scale * (
                                2 * target.numerator * target.denominator * size
                                - target.numerator**2 * mass_denominator
                            )
                        )
                        checked += 1
    return checked


def scalar_checks():
    checked = 0
    for p_num in range(1, 120):
        p = Fraction(p_num, 240)
        e, u = Fraction(1, 2) - p, 1 - p
        for x_num in range(241):
            x = Fraction(x_num, 240)
            phi = e**2 + u*(u - 4*e)*x + 2*e*x**2
            assert phi >= min(Fraction(1, 4), p) * max(0, 2*e - x)**2
            checked += 1
    return checked


def boundary_examples():
    candidates = [word for word in words(2, 6) if avoid(word, {"01"})]
    pairs = sum(first[-3:] == second[:3] for first in candidates for second in candidates)
    repeated = sum(word[:3] == word[-3:] for word in candidates)
    assert (len(candidates), pairs, repeated) == (36, 144, 4)
    expectation = (repeated * Fraction(16, 36) + (pairs - repeated) * Fraction(16*15, 36*35)) / 512
    assert expectation == Fraction(1, 18) < Fraction(1, 16)

    short = {"0000", "0001", "0010"}
    short.update([word for word in words(2, 5) if avoid(word, short)][:8])
    cells = defaultdict(list)
    for word in words(2, 10):
        if avoid(word, short):
            cells[word[:5], word[-5:]].append(word)
    common = sorted({row for row, _ in cells} & {column for _, column in cells})
    selected = set(list(row_column_order(cells, common))[:64])
    final = [word for word in words(2, 15) if avoid(word, short | selected)][:8192]
    code = short | selected | set(final)
    assert Counter(map(len, code)) == {4: 3, 5: 8, 10: 64, 15: 8192}
    verify_fix_free(code)


if __name__ == "__main__":
    actual = sum(actual_checks(*case) for case in (
        (2, {"01"}, 4, 1),
        (2, {"00", "11"}, 4, 1),
        (2, {"0"}, 4, 2),
        (2, {"01"}, 4, 2),
        (2, {"01"}, 6, 3),
        (2, {"01", "0000"}, 8, 4),
        (3, {"0"}, 2, 1),
        (3, {"01"}, 4, 2),
    ))
    integer = integer_checks()
    scalar = scalar_checks()
    boundary_examples()
    print(f"{actual:,} exact word-count comparisons, {integer:,} integer selection checks, "
          f"{scalar:,} rational inequalities, and both boundary examples passed.")
