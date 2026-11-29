"""Recover a 12-by-20 binary-adder code by exact clique search."""

import argparse
from itertools import combinations
import json

N = 6
SIZE = 1 << N
FULL = (1 << SIZE) - 1
COMPLEMENT = SIZE - 1


def ternary_word(bits):
    return sum(((bits >> i) & 1) * 3**i for i in range(N))


ENCODED = tuple(ternary_word(bits) for bits in range(SIZE))
PAIR_DIFFERENCES = tuple(
    tuple(abs(ENCODED[u] - ENCODED[v]) for v in range(SIZE))
    for u in range(SIZE)
)


def compatibility(first):
    forbidden = {
        PAIR_DIFFERENCES[u][v] for u, v in combinations(first, 2)
    }
    return tuple(
        sum(1 << v for v, delta in enumerate(row) if delta and delta not in forbidden)
        for row in PAIR_DIFFERENCES
    )


def find_clique(rows, size):
    def search(candidates, need):
        if need == 0:
            return ()
        if candidates.bit_count() < need:
            return None

        # Each color class is independent, so a clique takes at most one of its vertices.
        order = []
        bounds = []
        remaining = candidates
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                vertex = bit.bit_length() - 1
                order.append(bit)
                bounds.append(color)
                remaining ^= bit
                available &= ~(bit | rows[vertex])
        for bit, bound in zip(reversed(order), reversed(bounds)):
            if bound < need:
                return None
            vertex = bit.bit_length() - 1
            suffix = search(candidates & rows[vertex], need - 1)
            if suffix is not None:
                return (vertex,) + suffix
            candidates ^= bit
        return None

    return search(FULL, size)


def verify(first, second):
    # This check uses coordinate sums directly and does not use the search graph.
    distinct_outputs = {
        tuple(((a >> i) & 1) + ((b >> i) & 1) for i in range(N))
        for a in first
        for b in second
    }
    return len(distinct_outputs) == len(first) * len(second)


def first_codebooks():
    for tail in combinations(range(1, SIZE // 2), 5):
        representatives = (0,) + tail
        yield tuple(sorted(representatives + tuple(x ^ COMPLEMENT for x in representatives)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--exhaustive",
        action="store_true",
        help="Search every normalized complement-closed first code for a 21-word second code.",
    )
    args = parser.parse_args()
    target = 21 if args.exhaustive else 20
    tested = 0
    for tested, first in enumerate(first_codebooks(), 1):
        second = find_clique(compatibility(first), target)
        if second is None:
            continue
        second = tuple(sorted(second))
        if not verify(first, second):
            raise AssertionError("The search output has a collision")
        print(json.dumps({"first": first, "second": second, "tested": tested}))
        return
    if args.exhaustive:
        print(json.dumps({"tested": tested, "second_size_excluded": target}))
    else:
        raise RuntimeError("No witness found in the search family")


if __name__ == "__main__":
    main()
