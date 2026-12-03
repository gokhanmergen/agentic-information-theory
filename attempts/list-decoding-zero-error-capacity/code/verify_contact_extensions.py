"""Exhaust the two extensions of a six-word configuration in the attempt."""

from collections import Counter
from itertools import combinations, product
from math import comb


CORE = (
    (0, 0, 0), (1, 1, 1), (2, 2, 2),
    (0, 1, 2), (1, 2, 0), (2, 0, 1),
)
MASKS = ((0, 2, 1), (1, 0, 2), (2, 1, 0))
BINARY = (1, 2)


def trifferent(words):
    return all(
        any(len(set(column)) == 3 for column in zip(*triple))
        for triple in combinations(words, 3)
    )


def local_extensions(mask):
    """Return the old column and two new prefixes for each valid extension."""
    prefixes = [
        word for word in product(range(3), repeat=3)
        if all(symbol != excluded for symbol, excluded in zip(word, mask))
    ]
    extensions = []
    for old_column in product(BINARY, repeat=len(CORE)):
        old_words = tuple(word + (value,) for word, value in zip(CORE, old_column))
        for new_pair in combinations(prefixes, 2):
            new_words = tuple(word + (0,) for word in new_pair)
            if trifferent(old_words + new_words):
                extensions.append((old_column, new_pair))
    return extensions


def verify():
    extensions = {mask: local_extensions(mask) for mask in MASKS}
    assert all(len(options) == 8 for options in extensions.values())
    for first, second in combinations(MASKS, 2):
        shared, separate = Counter(), Counter()
        for (left, left_pair), (right, right_pair) in product(
            extensions[first], extensions[second]
        ):
            mixed = (len(set(left[:3])) > 1, len(set(right[:3])) > 1)
            if left == right:
                old = tuple(word + (value,) for word, value in zip(CORE, left))
                prefixes = sorted(set(left_pair) | set(right_pair))
                new = tuple(word + (0,) for word in prefixes)
                if trifferent(old + new):
                    shared[mixed] += 1
            old = tuple(word + (a, b) for word, a, b in zip(CORE, left, right))
            for x, y, z, t in product(BINARY, repeat=4):
                new = (
                    left_pair[0] + (0, x), left_pair[1] + (0, y),
                    right_pair[0] + (z, 0), right_pair[1] + (t, 0),
                )
                if trifferent(old + new):
                    separate[mixed] += 1
        assert shared == {(False, False): 2}, (first, second, shared)
        assert separate == {(False, False): 8}, (first, second, separate)
        print(f"{first} and {second}: {shared.total()} shared, {separate.total()} separate")

    # Base values for the degree estimate, then its difference lower bound.
    for degree in (5, 6):
        assert comb(degree, 3) - degree // 3 == 9 * (degree - 4)
    assert comb(6, 2) - 1 >= 9


if __name__ == "__main__":
    verify()
