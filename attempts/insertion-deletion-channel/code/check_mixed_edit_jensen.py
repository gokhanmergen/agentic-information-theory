"""Check the finite combinatorics and illustrate the limiting Jensen gaps."""

from collections import Counter
from itertools import permutations, product
from math import exp, log2
from random import Random


PAIRS = ("00", "01", "10", "11")


def render(word, edits):
    """Map edited indices to an empty string or a two-bit replacement."""
    return "".join(edits.get(index, bit) for index, bit in enumerate(word))


def check_finite_counts():
    balanced_cases = 0
    single_edit_cases = 0
    for n in range(1, 9):
        unchanged = Counter()
        positions = list(permutations(range(n), 2))
        for word in map("".join, product("01", repeat=n)):
            for deletion, replacement in positions:
                unchanged[deletion, replacement] += sum(
                    render(word, {deletion: "", replacement: pair}) == word
                    for pair in PAIRS
                )
                balanced_cases += 1
        for deletion, replacement in positions:
            distance = abs(deletion - replacement)
            assert unchanged[deletion, replacement] == 2 ** (n + 1 - distance)

        changed = 2 ** (n + 2) * len(positions) - sum(unchanged.values())
        assert changed == 2 ** (n + 2) * (n * n - 2 * n + 2) - 8

        for j in range(n):
            deletion_histogram = Counter()
            replacement_histogram = Counter()
            for word in map("".join, product("01", repeat=n)):
                deletion_output = render(word, {j: ""})
                compatible = sum(
                    render(word, {k: ""}) == deletion_output for k in range(n)
                )
                deletion_histogram[compatible] += 1
                for pair in PAIRS:
                    replacement_output = render(word, {j: pair})
                    compatible = sum(
                        render(word, {k: replacement_output[k:k + 2]})
                        == replacement_output
                        for k in range(n)
                    )
                    replacement_histogram[compatible] += 1
                    single_edit_cases += 1
            assert replacement_histogram == Counter({
                count: 4 * frequency
                for count, frequency in deletion_histogram.items()
            })
    print(f"{balanced_cases:,} balanced word-position cases (four pairs each)")
    print(f"{single_edit_cases:,} single-replacement cases")


def is_good(word, edits, width):
    locations = sorted(edits)
    for j in locations:
        if j < 4 * width or len(word) - 1 - j < 4 * width:
            return False
        if len(set(word[j + 2:j + width])) == 1:
            return False
        start = j + width
        stop = j + 2 * width + 3
        if word[start:stop - 2] == word[start + 2:stop]:
            return False
    return all(right - left > 8 * width
               for left, right in zip(locations, locations[1:]))


def parse(word, output, width):
    def matches(index, shift):
        position = index + shift
        return 0 <= position < len(output) and word[index] == output[position]

    offset = 0
    recovered = []
    for index in range(len(word)):
        if matches(index, offset):
            continue
        shifts = [
            shift for shift in (-1, 1)
            if all(matches(k, offset + shift)
                   for k in range(index + 1, index + 2 * width + 3))
        ]
        assert len(shifts) == 1
        shift = shifts[0]
        recovered.append((index, shift))
        offset += shift
    assert offset == len(output) - len(word)
    return recovered


def check_parser():
    rng = Random(20261208)
    width = 12
    retained = 0
    alternative_checks = 0
    for case in range(1200):
        word = "".join(rng.choices("01", k=365))
        locations = [52 + rng.randrange(5), 173 + rng.randrange(5),
                     294 + rng.randrange(5)]
        if case % 3 == 0:
            locations.pop((case // 3) % len(locations))
        edits = {j: rng.choice(("", *PAIRS)) for j in locations}
        if not is_good(word, edits, width):
            continue
        retained += 1
        output = render(word, edits)
        recovered = parse(word, output, width)
        assert len(recovered) == len(edits)
        for j, (mismatch, shift) in zip(locations, recovered):
            assert shift == len(edits[j]) - 1
            assert j <= mismatch <= j + width - 1
            old_offset = sum(len(edits[k]) - 1 for k in locations if k < j)
            for k in range(mismatch - width + 1, mismatch + 1):
                pair_start = k + old_offset
                replacement = output[pair_start:pair_start + 2] if shift == 1 else ""
                alternative = dict(edits)
                del alternative[j]
                alternative[k] = replacement
                if not is_good(word, alternative, width):
                    continue
                alternative_checks += 1
                same_output = render(word, alternative) == output
                window_start, window_end = j - width, j + width + 1
                window = word[window_start:window_end]
                same_window = (
                    render(window, {j - window_start: edits[j]})
                    == render(window, {k - window_start: replacement})
                )
                assert same_output == same_window
    print(f"{retained:,} good realizations, {alternative_checks:,} window comparisons")


def poisson_probabilities(mean):
    probabilities = [exp(-mean)]
    for k in range(1, 129):
        probabilities.append(probabilities[-1] * mean / k)
    return probabilities


def difference_entropy(mean):
    probabilities = poisson_probabilities(mean)
    lag_law = Counter()
    for deletions, p_d in enumerate(probabilities):
        for insertions, p_i in enumerate(probabilities):
            lag_law[insertions - deletions] += p_d * p_i
    return -sum(p * log2(p) for p in lag_law.values() if p > 0)


def illustrate_crossover():
    print("Floating-point illustration (d=i=1, lambda=1/2, counts 0..128)")
    for r in (0.01, 0.1, 1, 16):
        # The same affine terms cancel even without evaluating c.
        gap = 0.5 * difference_entropy(r) - difference_entropy(r / 2) + r
        print(f"r={r:g}: gap={gap:+.8f} bits/block")


if __name__ == "__main__":
    check_finite_counts()
    check_parser()
    illustrate_crossover()
