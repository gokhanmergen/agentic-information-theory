"""Exact finite checks for the greedy-gap converse and periodic inner-word test."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

from check_markov_shadow import reverse_law


def greedy_gaps(word, output):
    """Return the nonempty gaps before greedily matched output symbols."""
    gaps = set()
    position = 0
    for index, symbol in enumerate(output):
        match = word.index(symbol, position)
        if match > position:
            gaps.add(index)
        position = match + 1
    return gaps


def check_reverse_statistics():
    checked = 0
    for length in range(1, 9):
        for word in product(range(2), repeat=length):
            boundaries = [i for i in range(1, length) if word[i - 1] != word[i]]
            starts = [0, *boundaries, length]
            for theta in map(Fraction, ("0", "1/5", "1/2", "4/5", "1")):
                law = reverse_law(2, word, theta)
                mean_deletions = sum((length - len(y)) * p for y, p in law.items())
                mean_gaps = sum(len(greedy_gaps(word, y)) * p for y, p in law.items())

                first_keep = Fraction(1, 2)
                mean_boundary_gaps = Fraction()
                for left, right in reversed(list(zip(starts, starts[1:]))):
                    first_keep = 1 - theta ** (right - left) * first_keep
                    if left > 0:
                        mean_boundary_gaps += theta * first_keep

                assert mean_deletions <= theta * length
                assert mean_gaps >= mean_boundary_gaps
                assert mean_boundary_gaps >= theta * (len(boundaries) - 1) / (1 + theta)
                assert mean_gaps >= (1 - theta) * mean_deletions - 1
                if theta in (0, 1):
                    assert mean_deletions == theta * length / 2
                checked += 1
    return checked


def check_common_gap_witnesses():
    checked = 0
    for length in range(1, 7):
        parents = defaultdict(list)
        shadows = {}
        for word in product(range(2), repeat=length):
            shadow = {
                tuple(word[i] for i in indices)
                for size in range(length + 1)
                for indices in combinations(range(length), size)
            }
            shadows[word] = shadow
            for output in shadow:
                parents[output].append((word, greedy_gaps(word, output)))

        for output, fiber in parents.items():
            for count in (2, 3):
                for group in combinations(fiber, count):
                    shared = set.intersection(*(gaps for _, gaps in group))
                    if not shared:
                        continue
                    witness = tuple(
                        bit
                        for index, symbol in enumerate(output)
                        for bit in ((1 - symbol, symbol) if index in shared else (symbol,))
                    )
                    assert all(witness in shadows[word] for word, _ in group)
                    checked += 1
    return checked


def primitive_necklaces(max_period):
    words = []
    for period in range(1, max_period + 1):
        for bits in product("01", repeat=period):
            word = "".join(bits)
            if all(word < word[i:] + word[:i] for i in range(1, period)):
                words.append(word)
    return words


def reaches_two_thirds(left, right):
    """Decide whether the toroidal alignment graph has a cycle of ratio >= 2/3."""
    rows, columns = len(left), len(right)
    states = rows * columns
    scale = states + 1
    skip_weight, match_weight = 1 - scale, 1 + scale
    edges = []
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            start = i * columns + j
            next_row = ((i + 1) % rows) * columns
            next_column = (j + 1) % columns
            edges.append((start, next_row + j, skip_weight))
            edges.append((start, i * columns + next_column, skip_weight))
            if a == b:
                edges.append((start, next_row + next_column, match_weight))

    # In-place Bellman–Ford longest-path relaxation from a zero-weight super-source.
    value = [0] * states
    for _ in range(states):
        changed = False
        for start, end, weight in edges:
            candidate = value[start] + weight
            if candidate > value[end]:
                value[end] = candidate
                changed = True
        if not changed:
            return False
    return True


def check_periodic_inner_words():
    words = primitive_necklaces(10)
    low_neighbors = [set() for _ in words]
    for i, j in combinations(range(len(words)), 2):
        if not reaches_two_thirds(words[i], words[j]):
            low_neighbors[i].add(j)
    for i, neighbors in enumerate(low_neighbors):
        for j in neighbors:
            common = neighbors & low_neighbors[j]
            assert not common, (words[i], words[j], tuple(words[k] for k in common))
    return len(words), len(words) * (len(words) - 1) // 2


if __name__ == "__main__":
    print(f"{check_reverse_statistics():,} exact reverse-law cases checked")
    print(f"{check_common_gap_witnesses():,} exact common-gap witnesses checked")
    necklaces, pairs = check_periodic_inner_words()
    print(f"{necklaces:,} primitive necklaces and {pairs:,} exact cycle decisions checked")
