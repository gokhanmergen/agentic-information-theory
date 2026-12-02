"""Exact small checks for the sliding-window fix-free construction."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import islice, product


def words(alphabet, length):
    return map("".join, product(alphabet, repeat=length))


def minimum_and_positions(word, width):
    doubled = word + word
    substrings = [doubled[i : i + width] for i in range(len(word))]
    minimum = min(substrings)
    return minimum, [i for i, substring in enumerate(substrings) if substring == minimum]


def check_windows():
    count_cases = shift_cases = 0
    for size, max_length in ((2, 9), (3, 6)):
        alphabet = "012"[:size]
        for length in range(1, max_length + 1):
            for width in range(1, length + 1):
                minima = {
                    word: minimum_and_positions(word, width)
                    for word in words(alphabet, length)
                }
                for guard in range(length - width + 1):
                    counts = Counter(
                        minimum
                        for minimum, positions in minima.values()
                        if any(guard <= i <= length - width for i in positions)
                    )
                    assert length * sum(counts.values()) >= (
                        length - guard - width + 1
                    ) * size**length
                    assert max(counts.values()) <= length * size ** (length - width)
                    count_cases += 1
                    if guard == 0:
                        continue
                    # Checking shift d with guard d implies the result for larger guards.
                    for combined in words(alphabet, length + guard):
                        left, positions = minima[combined[:length]]
                        if any(guard <= i <= length - width for i in positions):
                            right, _ = minima[combined[guard:]]
                            assert right <= left
                        shift_cases += 1
    print(f"Verified {count_cases} window-count cases and {shift_cases} shifted windows")


def threshold(size, length, width, guard, levels):
    return 1 - Fraction(guard + width - 1, length) - Fraction(
        (levels - 1) * length, size**width
    )


def check_construction(alphabet, old_code, length, width, guard, demand):
    size = len(alphabet)
    border = max(map(len, old_code), default=0)
    old_mass = sum(Fraction(1, size ** len(word)) for word in old_code)
    new_mass = sum(Fraction(count, size**level) for level, count in demand.items())
    assert new_mass <= (1 - old_mass) ** 2 * threshold(
        size, length, width, guard, len(demand)
    )
    prefixes = [
        frame for frame in words(alphabet, border) if not frame.startswith(old_code)
    ]
    suffixes = [
        frame for frame in words(alphabet, border) if not frame.endswith(old_code)
    ]
    buckets = defaultdict(list)
    for word in words(alphabet, length):
        minimum, positions = minimum_and_positions(word, width)
        if any(guard <= i <= length - width for i in positions):
            buckets[minimum].append(word)

    available_buckets = iter(sorted(buckets, reverse=True))
    new_code = []
    for level, count in sorted(demand.items()):
        gap = level - 2 * border - length
        assert 0 <= gap <= guard
        words_per_core = len(prefixes) * len(suffixes) * size**gap
        cores = []
        while len(cores) * words_per_core < count:
            cores.extend(buckets[next(available_buckets)])
        candidates = (
            prefix + core + middle + suffix
            for prefix, core, middle, suffix in product(
                prefixes, cores, words(alphabet, gap), suffixes
            )
        )
        new_code.extend(islice(candidates, count))

    assert Counter(map(len, new_code)) == demand
    code = old_code + tuple(new_code)
    all_words = set(code)
    assert len(all_words) == len(code)
    for word in code:
        for cut in range(1, len(word)):
            assert word[:cut] not in all_words
            assert word[-cut:] not in all_words
    print(f"Verified {size}-ary extension of {len(old_code)} old words by {len(new_code)} words")


def main():
    check_windows()
    check_construction("01", (), 12, 8, 3, {n: 2 ** (n - 8) for n in range(12, 16)})
    check_construction(
        "01", ("00", "11"), 12, 8, 3, {n: 2 ** (n - 10) for n in range(16, 20)}
    )
    check_construction(
        "012", ("0", "2"), 7, 4, 2, {n: 3 ** (n - 6) for n in range(9, 12)}
    )
    bound = threshold(2, 512, 25, 100, 101)
    assert bound == Fraction(12391, 16384) > Fraction(3, 4)
    print(f"Verified exact bound for lengths 512 through 612: {bound}")


if __name__ == "__main__":
    main()
