"""Exact trifferent-code search with a normalized minimum-distance pair.

Run with Python 3.10 or later. All sets are bit masks of ternary word indices.
"""
from argparse import ArgumentParser
from itertools import product


def search(length, target, shorter_bound=None):
    words = list(product(range(3), repeat=length))
    symbol_masks = [[0 for _ in range(3)] for _ in range(length)]
    for index, word in enumerate(words):
        for coordinate, symbol in enumerate(word):
            symbol_masks[coordinate][symbol] |= 1 << index

    all_symbol_masks = [mask for coordinate in symbol_masks for mask in coordinate]
    required_per_symbol = max(0, target - shorter_bound) if shorter_bound is not None else 0
    word_index = {word: index for index, word in enumerate(words)}
    separated = {}

    def third_words(a, b):
        pair = (min(a, b), max(a, b))
        if pair not in separated:
            mask = 0
            for coordinate, (x, y) in enumerate(zip(words[a], words[b])):
                if x != y:
                    mask |= symbol_masks[coordinate][3 - x - y]
            separated[pair] = mask
        return separated[pair]

    zero = 0
    nodes = 0
    for minimum_distance in range(1, length + 1):
        # Coordinate permutations and independent symbol permutations send the
        # chosen minimum-distance pair to these two words.
        second = word_index[(1,) * minimum_distance
                            + (0,) * (length - minimum_distance)]
        far_enough = {}

        def distance_mask(index):
            if index not in far_enough:
                mask = 0
                for other, word in enumerate(words):
                    if sum(x != y for x, y in zip(words[index], word)) >= minimum_distance:
                        mask |= 1 << other
                far_enough[index] = mask
            return far_enough[index]

        def extend(chosen, candidates, chosen_mask):
            nonlocal nodes
            nodes += 1
            needed = target - len(chosen)
            if needed == 0:
                return chosen
            if required_per_symbol:
                # Removing any one symbol leaves at most shorter_bound words:
                # a group of at least three uses only two symbols in this
                # coordinate, so puncturing it is injective and trifferent.
                possible = chosen_mask | candidates
                if any((possible & mask).bit_count() < required_per_symbol
                       for mask in all_symbol_masks):
                    return None
            while candidates.bit_count() >= needed:
                lowest_bit = candidates & -candidates
                candidates ^= lowest_bit
                index = lowest_bit.bit_length() - 1
                rest = candidates & distance_mask(index)
                for previous in chosen:
                    rest &= third_words(previous, index)
                result = extend((*chosen, index), rest, chosen_mask | lowest_bit)
                if result is not None:
                    return result
            return None

        start = third_words(zero, second) & distance_mask(zero) & distance_mask(second)
        previous_nodes = nodes
        result = extend((zero, second), start, (1 << zero) | (1 << second))
        print(f"distance {minimum_distance}: {nodes - previous_nodes:,} nodes", flush=True)
        if result is not None:
            return [words[index] for index in result]
    return None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("target", type=int)
    parser.add_argument('--shorter-bound', type=int,
                        help='independently established upper bound at length n-1 (at least 2)')
    args = parser.parse_args()
    if args.length < 1 or args.target < 3:
        parser.error("length must be at least 1 and target at least 3")
    if args.shorter_bound is not None and args.shorter_bound < 2:
        parser.error('shorter-bound must be at least 2')
    example = search(args.length, args.target, args.shorter_bound)
    if example is None:
        print(f"No length-{args.length} code of size {args.target} exists.")
    else:
        print(f"Found {len(example)} words:", " ".join("".join(map(str, w)) for w in example))

