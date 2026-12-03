"""Exact finite checks for the binary greedy deletion-shadow converse."""

from collections import Counter
from itertools import groupby, product
from math import comb


def run_lengths(word):
    return tuple(sum(1 for _ in run) for _, run in groupby(word))


def polynomial_from_recurrence(lengths):
    previous_previous = previous = Counter({(0, 0): 1})
    for length in lengths[:-1]:
        current = previous.copy()
        for deleted in range(1, min(2, length) + 1):
            parent = previous_previous if deleted == length else previous
            singleton = int(length == 1)
            for (total, singles), count in parent.items():
                current[total + deleted, singles + singleton] += count
        previous_previous, previous = previous, current
    return previous


def check_word(word):
    groups = [tuple(run) for _, run in groupby(range(len(word)), word.__getitem__)]
    lengths = tuple(map(len, groups))
    choices = [range(min(2, length) + 1) for length in lengths[:-1]] + [(0,)]
    explicit = Counter()
    outputs = set()
    for deletions in product(*choices):
        if any(
            deletions[i] == lengths[i] and deletions[i - 1] > 0
            for i in range(1, len(groups))
        ):
            continue

        kept = tuple(
            position
            for run, deleted in zip(groups, deletions)
            for position in run[: len(run) - deleted]
        )
        output = "".join(word[position] for position in kept)
        assert output not in outputs
        outputs.add(output)

        next_position = 0
        leftmost = []
        for bit in output:
            match = word.index(bit, next_position)
            leftmost.append(match)
            next_position = match + 1
        assert kept == tuple(leftmost)

        total = sum(deletions)
        singles = sum(d for d, length in zip(deletions, lengths) if length == 1)
        full = sum(d == length for d, length in zip(deletions, lengths))
        output_lengths = run_lengths(output)
        assert len(output_lengths) == len(lengths) - 2 * full + int(
            deletions[0] == lengths[0]
        )
        assert abs(output_lengths.count(1) - lengths.count(1)) <= 3 * total
        explicit[total, singles] += 1

    assert polynomial_from_recurrence(lengths) == explicit
    runs = len(lengths) - 1
    singleton_runs = lengths[:-1].count(1)
    assert explicit[1, 0] == runs - singleton_runs
    assert explicit[1, 1] == singleton_runs
    second_coefficient = sum(count for (total, _), count in explicit.items() if total == 2)
    log_second_doubled = 2 * second_coefficient - runs**2
    first_singleton = int(lengths[:-1][:1] == (1,))
    assert log_second_doubled == runs - 4 * singleton_runs + 2 * first_singleton
    return len(outputs), (len(lengths), lengths.count(1))


def main():
    checked_words = checked_patterns = checked_types = 0
    for length in range(1, 14):
        types = Counter()
        for bits in product("01", repeat=length):
            patterns, run_type = check_word("".join(bits))
            checked_words += 1
            checked_patterns += patterns
            types[run_type] += 1
        for (runs, singletons), count in types.items():
            if runs == singletons:
                assert runs == length and count == 2
            else:
                expected = 2 * comb(runs, singletons) * comb(
                    length - runs - 1, runs - singletons - 1
                )
                assert count == expected
            checked_types += 1
    print(f"{checked_words} words, {checked_patterns} greedy patterns, {checked_types} types")


if __name__ == "__main__":
    main()
