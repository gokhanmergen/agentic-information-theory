"""Exact checks for the syndrome-weighted binary-box bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def ternary_words(length):
    return list(product(range(3), repeat=length))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right)) % 3


def syndrome(rows, word):
    return tuple(dot(row, word) for row in rows)


def noise_counts(rows, width):
    return Counter(syndrome(rows, word) for word in product((1, 2), repeat=width))


def check_fourier():
    checked = 0
    even_checked = 0
    for width in range(1, 5):
        words = ternary_words(width)
        for rank in range(1, min(2, width) + 1):
            syndromes = ternary_words(rank)
            for rows in product(words, repeat=rank):
                columns = tuple(zip(*rows))
                dual = {u: syndrome(columns, u) for u in syndromes}
                if len(set(dual.values())) < len(syndromes):
                    continue
                counts = noise_counts(rows, width)
                weights = {u: sum(x != 0 for x in v) for u, v in dual.items()}
                # Pair conjugate characters to keep inversion in the integers.
                inverse_terms = [
                    (u, (-1) ** w * 2 ** (width - w))
                    for u, w in weights.items()
                    if u < tuple(-a % 3 for a in u)
                ]
                for s in syndromes:
                    inverse = 2**width + sum(
                        coef * (2 if dot(u, s) == 0 else -1)
                        for u, coef in inverse_terms
                    )
                    assert inverse == 3**rank * counts[s]
                factor = Fraction(3**rank * max(counts.values()), 2**width)
                for denominator in (2, 4):
                    enumerator = sum(Fraction(1, denominator**w) for w in weights.values())
                    product_bound = Fraction(1)
                    for row in rows:
                        w = sum(x != 0 for x in row)
                        product_bound *= 1 + Fraction(2, denominator**w)
                    assert enumerator >= product_bound
                    if denominator == 4:
                        assert factor >= enumerator
                    if denominator == 2 and all(w % 2 == 0 for w in weights.values()):
                        assert factor == enumerator
                        even_checked += 1
                checked += 1
    return checked, even_checked


def uniform(values):
    return {value: Fraction(1, len(values)) for value in values}


def scalar_witnesses(width, allowed):
    if len(allowed) == 3:
        return uniform(allowed), uniform(allowed), Fraction(1, 3)
    if len(allowed) == 1:
        b = allowed[0]
        mask = b if width % 2 == 0 else (b + 1) % 3
        coefficient = 2 if width % 2 == 0 else 1
    elif width % 2 == 0:
        return uniform(allowed), uniform(allowed), (1 + Fraction(1, 2 ** (width + 1))) / 3
    else:
        mask = next(s for s in range(3) if s not in allowed)
        coefficient = 1
    return uniform((mask,)), uniform(allowed), (1 + Fraction(coefficient, 2**width)) / 3


def tensor_law(first, second):
    return {(x, y): px * py for x, px in first.items() for y, py in second.items()}


def check_game(counts, width, mask_law, input_law, value):
    all_syndromes = ternary_words(len(next(iter(input_law))))

    def payoff(s, b):
        diff = tuple((si - bi) % 3 for si, bi in zip(s, b))
        return Fraction(counts[diff], 2**width)

    assert sum(mask_law.values()) == sum(input_law.values()) == 1
    assert min(
        sum(weight * payoff(s, b) for s, weight in mask_law.items()) for b in input_law
    ) == value
    assert max(
        sum(weight * payoff(s, b) for b, weight in input_law.items()) for s in all_syndromes
    ) == value


def check_product_games():
    subsets = [allowed for k in range(1, 4) for allowed in combinations(range(3), k)]
    witnesses = {}
    scalar_checked = 0
    pair_checked = 0
    for width in range(1, 7):
        counts = noise_counts(((1,) * width,), width)
        for allowed in subsets:
            mask, source, value = scalar_witnesses(width, allowed)
            check_game(
                counts, width,
                {(s,): weight for s, weight in mask.items()},
                {(b,): weight for b, weight in source.items()}, value,
            )
            witnesses[width, allowed] = mask, source, value
            scalar_checked += 1
    for first, second in product(range(1, 7), repeat=2):
        rows = ((1,) * first + (0,) * second, (0,) * first + (1,) * second)
        counts = noise_counts(rows, first + second)
        for first_set, second_set in product(subsets, repeat=2):
            mask_a, source_a, value_a = witnesses[first, first_set]
            mask_b, source_b, value_b = witnesses[second, second_set]
            check_game(
                counts, first + second, tensor_law(mask_a, mask_b),
                tensor_law(source_a, source_b), value_a * value_b,
            )
            pair_checked += 1
    return scalar_checked, pair_checked


def check_overlapping_example():
    rows = ((0, 1, 1, 2), (2, 2, 0, 2))
    counts = noise_counts(rows, 4)
    assert counts[0, 0] == 0
    assert set(counts.values()) == {2}
    assert len(counts) == 8
    factor = Fraction(9 * max(counts.values()), 16)
    assert factor == Fraction(9, 8) < Fraction(9, 8) ** 2


def check_box_shortening():
    # Exhaust all trifferent codes and all partial masks on the ternary square.
    words = ternary_words(2)
    checked = 0
    for size in range(1, len(words) + 1):
        for code in combinations(words, size):
            if any(
                all(len(set(column)) < 3 for column in zip(*triple))
                for triple in combinations(code, 3)
            ):
                continue
            for k, expected in enumerate((4, 3, 2)):
                for coords in combinations(range(2), k):
                    for mask in ternary_words(k):
                        survivors = [
                            x for x in code if all(x[i] != a for i, a in zip(coords, mask))
                        ]
                        assert len(survivors) <= expected
                        if len(survivors) >= 3:
                            projections = {
                                tuple(x[i] for i in range(2) if i not in coords)
                                for x in survivors
                            }
                            assert len(projections) == len(survivors)
                        checked += 1
    return checked


if __name__ == "__main__":
    matrices, even_spaces = check_fourier()
    scalar_games, product_games = check_product_games()
    check_overlapping_example()
    masks = check_box_shortening()
    print(f"Exact Fourier counts for {matrices} matrices, including {even_spaces} even row spaces")
    print(f"Exact certificates for {scalar_games} scalar games and {product_games} product games")
    print(f"Exact overlapping counterexample and {masks} partial-mask checks")
