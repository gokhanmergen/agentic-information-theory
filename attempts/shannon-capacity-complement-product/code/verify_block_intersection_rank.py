"""Check the block-row compression over integers and small prime fields."""

from collections import Counter
from itertools import combinations, product
from math import comb


def check_compression(ground_size, layer, modulus, block_size):
    order = layer // modulus
    core = tuple(range(layer - order))
    markers = tuple(range(layer - order, layer))
    remaining = tuple(range(layer, ground_size))
    labels = list(combinations(remaining, order))
    columns = [frozenset(core + label) for label in labels]
    offsets = Counter(map(sum, product(range(modulus), repeat=order)))
    zero = (0,) * (block_size**2)
    identity = tuple(int(i == j) for i in range(block_size) for j in range(block_size))
    step_endpoints = {layer - modulus * j for j in range(1, order + 1)}

    def block(intersection):
        if intersection == layer:
            return identity
        if intersection in step_endpoints:
            return zero
        # Vary all entries, including the off-diagonal entries inside each block.
        return tuple(
            (intersection + 2) ** (i + 1) - (j + 1) * (intersection + i + 1)
            for i in range(block_size)
            for j in range(block_size)
        )

    kernel = [block(intersection) for intersection in range(layer + 1)]
    for index, label in enumerate(labels):
        spare = tuple(v for v in remaining if v not in label)
        weights = Counter()
        for offset, multiplicity in offsets.items():
            overlap = layer - modulus * order + offset
            row_core = core[:overlap] + spare[: layer - order - overlap]
            for choices in product((0, 1), repeat=order):
                selected = tuple(v if pick else a for pick, v, a in zip(choices, label, markers))
                row = frozenset(row_core + selected)
                assert len(row) == layer
                weights[row] += multiplicity * (-1) ** (order - sum(choices))

        for column_index, column in enumerate(columns):
            result = [0] * (block_size**2)
            for row, weight in weights.items():
                for entry, value in enumerate(kernel[len(row & column)]):
                    result[entry] += weight * value
            expected = identity if index == column_index else zero
            assert tuple(result) == expected, (ground_size, layer, modulus, index, column_index)
            for characteristic in (2, 3, 5, 7):
                assert all((a - b) % characteristic == 0 for a, b in zip(result, expected))

    return len(labels) ** 2


def check_alon_kernels(prime):
    layer = prime**2 - 1
    for intersection in range(layer + 1):
        fits_graph = comb(intersection, prime - 1) % prime
        fits_complement = 1
        for j in range(1, prime):
            fits_complement *= intersection - (layer - prime * j)
        if intersection == layer:
            assert fits_graph == 1 and fits_complement != 0
        elif (layer - intersection) % prime == 0:
            assert fits_complement == 0
        else:
            assert fits_graph == 0
    return layer + 1


def main():
    compressed_blocks = sum(
        check_compression(ground_size, layer, modulus, block_size)
        for layer in range(2, 8)
        for ground_size in (2 * layer, 2 * layer + 1)
        for modulus in range(2, layer + 1)
        for block_size in (1, 2, 3)
    )
    kernel_values = sum(check_alon_kernels(prime) for prime in (2, 3, 5, 7, 11, 13, 17, 19))
    print(f"Verified {compressed_blocks:,} compressed blocks and {kernel_values:,} Alon kernel values.")


if __name__ == "__main__":
    main()
