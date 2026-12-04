"""Check the Boolean-power rank formula against the full subset graph."""

from collections import deque
from itertools import permutations


def permute(mask, permutation):
    return sum(1 << image for state, image in enumerate(permutation) if mask >> state & 1)


def disjunction(masks):
    union = 0
    for mask in masks:
        union |= mask
    return union


def boolean_rank_lengths(permutation, merges):
    n = len(permutation)
    full = (1 << n) - 1
    closure = [1 << state for state in range(n)]
    for source, target in merges:
        closure[source] |= 1 << target
    for middle, reachable in enumerate(closure):
        for source, targets in enumerate(closure):
            if targets >> middle & 1:
                closure[source] |= reachable

    relation = tuple(permute(row, permutation) for row in closure)
    power = relation
    exponent = 1
    results = {n: (0, 0, permute(full, permutation))}
    seen = set()
    while power not in seen and len(results) < n:
        seen.add(power)
        for targets in range(1, full + 1):
            rank = targets.bit_count()
            if rank not in results and all(targets & row for row in power):
                results[rank] = (n - rank + exponent - 1, exponent - 1, targets)
        power = tuple(
            disjunction(relation[j] for j in range(n) if row >> j & 1)
            for row in power
        )
        exponent += 1
    return results


def backward_word(permutation, merges, rotations, targets):
    n = len(permutation)
    inverse = tuple(permutation.index(i) for i in range(n))
    current = permute(targets, inverse)
    reverse_word = []
    for phase in range(rotations, -1, -1):
        previous = -1
        while current != previous:
            previous = current
            for source, target in merges:
                if current >> target & 1 and not (current >> source & 1):
                    current |= 1 << source
                    reverse_word.append((source, target))
        if phase:
            current = permute(current, inverse)
            reverse_word.append(None)
    assert current == (1 << n) - 1
    return reverse_word[::-1]


def step(mask, permutation, letter):
    if letter is None:
        return permute(mask, permutation)
    source, target = letter
    if mask >> source & 1:
        return (mask ^ (1 << source)) | (1 << target)
    return mask


def exhaustive_distances(permutation, merges):
    full = (1 << len(permutation)) - 1
    queue = deque([(full, 0)])
    seen = {full}
    lengths = {}
    while queue:
        mask, length = queue.popleft()
        lengths.setdefault(mask.bit_count(), length)
        for letter in (None, *merges):
            image = step(mask, permutation, letter)
            if image not in seen:
                seen.add(image)
                queue.append((image, length + 1))
    return lengths


def check():
    automata = witnesses = 0
    for n in range(2, 5):
        pairs = [(x, y) for x in range(n) for y in range(n) if x != y]
        for permutation in permutations(range(n)):
            for alphabet in range(1 << len(pairs)):
                merges = tuple(pair for j, pair in enumerate(pairs) if alphabet >> j & 1)
                actual = exhaustive_distances(permutation, merges)
                claimed = boolean_rank_lengths(permutation, merges)
                assert actual == {rank: details[0] for rank, details in claimed.items()}
                for rank, (length, rotations, targets) in claimed.items():
                    word = backward_word(permutation, merges, rotations, targets)
                    image = (1 << n) - 1
                    for letter in word:
                        image = step(image, permutation, letter)
                    assert len(word) == length and image.bit_count() == rank
                    witnesses += 1
                if n >= 3 and actual.get(1) == (n - 1) ** 2:
                    state = 0
                    for _ in range(1, n):
                        state = permutation[state]
                        assert state != 0
                    assert len(merges) == 1 and permutation[merges[0][0]] == merges[0][1]
                automata += 1
    print(f"{automata:,} automata and {witnesses:,} witnesses checked")


if __name__ == "__main__":
    check()
