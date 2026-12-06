"""Exact finite checks for the short-difference and Hamming-ball bounds."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod


def log_bounds(x):
    """Bound ln(x) for x >= 1 using the positive atanh series."""
    ratio = (x - 1) / (x + 1)
    assert 0 <= ratio < 1
    power = ratio
    partial = Fraction(0)
    for j in range(64):
        partial += 2 * power / (2 * j + 1)
        power *= ratio**2
    return partial, partial + 2 * power / (129 * (1 - ratio**2))


def entropy_bounds(t):
    first_lo, first_hi = log_bounds(2 / t)
    second_lo, second_hi = log_bounds(1 / (1 - t))
    base_lo, base_hi = log_bounds(Fraction(3))
    return (
        (t * first_lo + (1 - t) * second_lo) / base_hi,
        (t * first_hi + (1 - t) * second_hi) / base_lo,
    )


def ball_distance(t):
    return 2 * t - Fraction(3, 2) * t**2


def check_constants():
    lower_t, upper_t = Fraction(3115648, 10**7), Fraction(3115649, 10**7)
    _, low_entropy_hi = entropy_bounds(lower_t)
    high_entropy_lo, _ = entropy_bounds(upper_t)
    assert ball_distance(lower_t) / 2 < 1 - low_entropy_hi
    assert ball_distance(upper_t) / 2 > 1 - high_entropy_lo
    log_three_lo, log_three_hi = log_bounds(Fraction(3))
    log_two_lo, log_two_hi = log_bounds(Fraction(2))
    assert ball_distance(lower_t) * log_three_lo / (2 * log_two_hi) > Fraction(378425, 10**6)
    assert ball_distance(upper_t) * log_three_hi / (2 * log_two_lo) < Fraction(378435, 10**6)

    t = Fraction(311, 1000)
    assert ball_distance(t) < Fraction(239, 500) < Fraction(12, 25)
    entropy_lo, _ = entropy_bounds(t)
    assert 1 - entropy_lo + Fraction(1, 10**7) / log_three_lo < Fraction(6, 25)

    rate = Fraction(20, 91)
    delta = 2 * rate
    radicand = 2 * delta * (1 - delta)
    scale = 10**6
    sqrt_lo = Fraction(isqrt(radicand.numerator * scale**2 // radicand.denominator), scale)
    assert sqrt_lo**2 <= radicand
    entropy_arg_hi = (2 - delta - 2 * sqrt_lo) / 3
    assert 0 < entropy_arg_hi < Fraction(2, 3)
    assert entropy_bounds(entropy_arg_hi)[1] < rate
    assert Fraction(348335, 10**6) < rate * log_three_lo / log_two_hi
    assert rate * log_three_hi / log_two_lo < Fraction(348345, 10**6)


def distance(x, y):
    return sum(a != b for a, b in zip(x, y))


def is_trifferent(words):
    return all(
        any(len(set(column)) == 3 for column in zip(*triple))
        for triple in combinations(words, 3)
    )


def rank_mod_three(matrix):
    rows = [row.copy() for row in matrix]
    rank = 0
    for col in range(len(rows)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        for i in range(rank + 1, len(rows)):
            multiplier = rows[i][col] * rows[rank][col]
            rows[i] = [(x - multiplier * y) % 3 for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def shift(x, h):
    return tuple((a + b) % 3 for a, b in zip(x, h))


def check_parent(encode):
    messages = tuple(product(range(3), repeat=2))
    encoded = {x: encode(*x) for x in messages}
    n = len(encoded[(0, 0)])
    k = 2
    directions = tuple(u for u in messages if u != (0, 0))
    balls = []
    for radius in range(2 * n // 3 + 1):
        # Every center is allowed, including centers outside the parent.
        best = max(
            ({v for v in messages if distance(encoded[v], center) <= radius}
             for center in product(range(3), repeat=n)),
            key=len,
        )
        volume = sum(comb(n, j) * 2**j for j in range(radius + 1))
        assert len(best) * 3**n >= 3**k * volume
        balls.append(best)

    codes = matrices = ball_checks = 0
    for mask in range(1, 1 << len(messages)):
        code = {x for i, x in enumerate(messages) if mask >> i & 1}
        if not is_trifferent([encoded[x] for x in code]):
            continue
        codes += 1
        density = Fraction(len(code), 3**k)
        overlaps = {}
        for u in directions:
            word = encoded[u]
            support = [i for i, symbol in enumerate(word) if symbol]
            overlap = [x for x in code if shift(x, u) in code]
            matrix = []
            for x in overlap:
                row = []
                for z in overlap:
                    value = prod(
                        1 + (encoded[z][i] - encoded[x][i]) * word[i]
                        for i in support
                    ) % 3
                    expected = 0
                    if z == x:
                        expected = 1
                    elif z == shift(x, u):
                        expected = (-1)**len(support) % 3
                    assert value == expected
                    row.append(value)
                matrix.append(row)
            rank = rank_mod_three(matrix)
            monomials = sum(sum(exps) <= len(support) // 2 for exps in messages)
            assert 2 * len(overlap) <= 3 * rank <= 6 * monomials
            overlaps[u] = Fraction(len(overlap), 3**k)
            assert overlaps[u] >= density - Fraction(1, 3)
            matrices += 1

        for radius, ball in enumerate(balls):
            restrictions = [
                [encoded[x] for v in ball if (x := shift(v, h)) in code]
                for h in messages
            ]
            for d in range(1, n + 1):
                theta = 1 - n * ball_distance(Fraction(radius, n)) / (d + 1)
                eta = Fraction(3 * sum(sum(exps) <= d // 2 for exps in messages), 3**k)
                count = 0
                for words in restrictions:
                    local = 2 * sum(distance(x, y) <= d for x, y in combinations(words, 2))
                    assert local >= theta * len(words)**2 - len(words)
                    count += local
                average = Fraction(count, 3**k)
                ordered_close = [
                    (x, y) for x in ball for y in ball
                    if x != y and distance(encoded[x], encoded[y]) <= d
                ]
                assert average == sum(
                    overlaps[tuple((b - a) % 3 for a, b in zip(x, y))]
                    for x, y in ordered_close
                )
                assert average <= eta * len(ball)**2
                if theta > 0:
                    assert average >= theta * density**2 * len(ball)**2 - density * len(ball)
                ball_checks += 1
    return codes, matrices, ball_checks


def main():
    check_constants()
    assert is_trifferent([(0, 0), (0, 1), (1, 2), (2, 2)])
    assert not is_trifferent([(0, 0), (0, 1), (1, 0)])
    square = check_parent(lambda a, b: (a, b))
    tetracode = check_parent(lambda a, b: (a, b, (a + b) % 3, (a + 2 * b) % 3))
    codes, matrices, ball_checks = (sum(counts) for counts in zip(square, tetracode))
    print(f"Checked {codes} codes, {matrices} matrices, {ball_checks} ball inequalities, and rate intervals.")


if __name__ == "__main__":
    main()
