"""Check canonical LCS restrictions, transfer weights, and rate certificates."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import floor


def subsequences(word):
    result = {""}
    for bit in word:
        result |= {prefix + bit for prefix in result}
    return result


def greedy_gaps(word, witness):
    gaps = []
    start = 0
    for bit in witness:
        match = word.index(bit, start)
        gaps.append(match > start)
        start = match + 1
    return gaps


def witness_key(word):
    transitions = sum(a != b for a, b in zip(word, word[1:]))
    return -len(word), -transitions, word


def check_witnesses():
    count = 0
    for n in range(1, 9):
        words = ["0" + "".join(bits) for bits in product("01", repeat=n - 1)]
        shadows = [subsequences(word) for word in words]
        for i, j in combinations_with_replacement(range(len(words)), 2):
            witness = min(shadows[i] & shadows[j], key=witness_key)
            assert witness.startswith("0")
            first = greedy_gaps(words[i], witness)
            second = greedy_gaps(words[j], witness)
            assert not any(gap_i and gap_j for gap_i, gap_j in zip(first, second))
            for k in range(len(witness) - 1):
                if (witness[k:k + 2] == "11" or
                        (k > 0 and witness[k - 1:k + 2] == "000")):
                    assert not ((first[k] or first[k + 1]) and
                                (second[k] or second[k + 1]))
            count += 1
    # This witness satisfies the old same-slot rule and violates the new one.
    first, second = "0011", "0101"
    assert greedy_gaps(first, "011") == [False, True, False]
    assert greedy_gaps(second, "011") == [False, False, True]
    common = subsequences(first) & subsequences(second)
    assert min(common, key=witness_key) == "001"
    first, second = "0100", "0010"
    assert greedy_gaps(first, "000") == [False, True, False]
    assert greedy_gaps(second, "000") == [False, False, True]
    assert min(subsequences(first) & subsequences(second), key=witness_key) == "010"
    print(f"{count:,} word pairs checked through length eight")


def transfer_matrix(x, y):
    flip = y**2
    gap = flip * x / (1 - x)
    return (
        (1, 2 * gap, flip, 2 * gap),
        (1, gap, flip, 2 * gap),
        (flip + 2 * gap, 0, 1, 2 * gap),
        (flip + 2 * gap, 0, 1, gap),
    )


def check_transfer():
    count = 0
    for x, y in [(Fraction(1, 7), Fraction(3, 4)),
                 (Fraction(29, 70), Fraction(9, 26))]:
        matrix = transfer_matrix(x, y)
        state_weights = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        for steps in range(6):
            direct = Fraction(0)
            for suffix in product("01", repeat=steps):
                witness = "0" + "".join(suffix)
                for owners in product(range(3), repeat=steps):
                    # Owner 0 means both gaps are empty. Otherwise only that
                    # parent has a nonempty gap.
                    previous_owner = 0
                    weight = Fraction(1)
                    for k, owner in enumerate(owners, start=1):
                        previous_bit, bit = witness[k - 1:k + 1]
                        restricted = (previous_bit == bit == "1" or
                                      (k >= 2 and witness[k - 2:k + 1] == "000"))
                        cross_gap = previous_owner and owner and previous_owner != owner
                        if restricted and cross_gap:
                            weight = Fraction(0)
                            break
                        for parent in (1, 2):
                            if parent == owner:
                                transitions = 2 if bit == previous_bit else 1
                                weight *= y**transitions * x / (1 - x)
                            elif bit != previous_bit:
                                weight *= y
                        previous_owner = owner
                    direct += weight
                    count += 1
            assert direct == sum(state_weights)
            state_weights = tuple(
                sum(weight * row[col] for weight, row in zip(state_weights, matrix))
                for col in range(4)
            )
    print(f"{count:,} exact transfer paths checked")


def rate_power(delta, x, y, growth):
    """Return 2 ** (delta.denominator * rate)."""
    m, n = delta.numerator, delta.denominator
    return (1 + y)**(2 * n) * x**(2 * m) / growth**(n - m)


def old_growth(x, y):
    return 1 + y**2 * (1 + 3 * x) / (1 - x)


def old_rate_upper_power(delta, left, right):
    # At every stationary point under consideration, v(y) increases and
    # x(y) decreases on [left, right].
    def stationary_x(y):
        v = y * (1 - delta - delta * y)
        return (1 - v) / (1 + 3 * v)

    x_low, x_high = stationary_x(right), stationary_x(left)
    assert 0 < x_low <= x_high < 1
    return rate_power(delta, x_high, right, old_growth(x_low, left))


def check_rates():
    points = (
        (Fraction(1, 10), Fraction(77, 500), Fraction(18, 25),
         Fraction(188234, 100000), (100000, 95226, 100643, 95839),
         Fraction(2037, 10000)),
        (Fraction(81, 500), Fraction(207, 500), Fraction(5, 14),
         Fraction(147238, 100000), (100000, 94233, 101733, 95865),
         Fraction(11, 10000)),
    )
    for delta, x, y, growth, vector, target in points:
        assert 0 < x * (1 + y) < 1
        for row, entry in zip(transfer_matrix(x, y), vector):
            weighted_row = sum(weight * component for weight, component in zip(row, vector))
            assert weighted_row < growth * entry
        power = rate_power(delta, x, y, growth)
        rounded = Fraction(floor(power * 10**9), 10**9)
        assert rounded**target.denominator > 2**(delta.denominator * target.numerator)

    left, right = Fraction(712243, 10**6), Fraction(712245, 10**6)

    def polynomial(y):
        return 28 + 116*y - 255*y**2 + 54*y**3 - 3*y**4

    assert polynomial(left) > 0 > polynomial(right)
    old_tenth = old_rate_upper_power(Fraction(1, 10), left, right)
    assert old_tenth**200 < 2**390  # Rate < 39/200.

    left, right = Fraction(157211, 10**6), Fraction(157213, 10**6)

    def cubic(y):
        return 12*y**3 - 123*y**2 + 318*y - 47

    assert cubic(left) < 0 < cubic(right)
    delta = Fraction(4, 25)
    assert old_rate_upper_power(delta, left, right) < 1
    assert old_rate_upper_power(delta, Fraction(1, 4), Fraction(1, 4)) < 1
    print("Exact rate and optimized benchmark comparisons passed")


if __name__ == "__main__":
    check_witnesses()
    check_transfer()
    check_rates()
