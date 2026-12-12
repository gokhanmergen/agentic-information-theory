"""Check the incidence and block constructions in the 2026-12-11 attempt."""

from itertools import combinations, product
from math import comb


def plane_lines(prime):
    """Index affine points first, then the p+1 points at infinity."""
    infinity = prime**2
    lines = []
    for slope, intercept in product(range(prime), repeat=2):
        lines.append(
            frozenset(
                [prime * x + (slope * x + intercept) % prime for x in range(prime)]
                + [infinity + slope]
            )
        )
    for x in range(prime):
        lines.append(
            frozenset(
                [prime * x + y for y in range(prime)] + [infinity + prime]
            )
        )
    lines.append(frozenset(range(infinity, infinity + prime + 1)))
    return lines


def allocation(ground, weight, modulus, spare, planes):
    free = modulus - 1
    chosen_blocks, core = divmod(weight - free - planes * (modulus + 1), modulus)
    remaining = ground - weight - spare - planes * modulus**2
    available_blocks = chosen_blocks + remaining // modulus
    assert 0 <= chosen_blocks <= available_blocks
    used = free + spare + planes * (modulus**2 + modulus + 1) + core
    assert used + modulus * available_blocks <= ground
    assert free + planes * (modulus + 1) + core + modulus * chosen_blocks == weight
    return chosen_blocks, available_blocks, core


def check_allocations():
    checked = 0
    for modulus in range(2, 31):
        for weight in range(modulus, 4 * modulus + 1):
            for ground in (2 * weight, 2 * weight + 1, 3 * weight, 2 * weight**2):
                quotient = weight // modulus
                divisor = max(2, (quotient + 1).bit_length())
                spare = (ground - weight) // divisor
                max_planes = min(
                    (weight - modulus + 1) // (modulus + 1),
                    (ground - weight - spare) // modulus**2,
                )
                for planes in (0, max_planes):
                    chosen, _, _ = allocation(ground, weight, modulus, spare, planes)
                    if planes == 0:
                        assert chosen in (quotient - 1, quotient)
                    checked += 1
    return checked


def check_witness(ground, weight, modulus, spare, planes):
    free = modulus - 1
    chosen, available, core_size = allocation(ground, weight, modulus, spare, planes)
    point_count = modulus**2 + modulus + 1
    choices = []
    for plane in range(planes):
        start = free + spare + plane * point_count
        choices.append(
            [frozenset(start + point for point in line) for line in plane_lines(modulus)]
        )
    block_start = free + spare + planes * point_count
    blocks = [
        frozenset(range(start, start + modulus))
        for start in range(block_start, block_start + available * modulus, modulus)
    ]
    core_start = block_start + available * modulus
    core = frozenset(range(core_start, core_start + core_size))
    vertices = []
    for free_points in combinations(range(free + spare), free):
        for lines in product(*choices):
            for selected in combinations(blocks, chosen):
                vertex = core.union(free_points, *lines, *selected)
                assert len(vertex) == weight
                assert 0 <= min(vertex) <= max(vertex) < ground
                vertices.append((free_points, vertex))
    expected = comb(free + spare, free) * point_count**planes * comb(available, chosen)
    assert len(vertices) == len({vertex for _, vertex in vertices}) == expected
    for (free_left, left), (free_right, right) in combinations(vertices, 2):
        distance = weight - len(left & right)
        assert (distance % modulus == 0) == (free_left == free_right)
    return comb(expected, 2)


def main():
    line_pairs = 0
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        lines = plane_lines(prime)
        point_count = prime**2 + prime + 1
        assert len(set(lines)) == point_count
        assert set().union(*lines) == set(range(point_count))
        assert all(len(line) == prime + 1 for line in lines)
        for left, right in combinations(lines, 2):
            assert len(left & right) == 1
            line_pairs += 1

    allocations = check_allocations()
    cases = (
        (8, 4, 2, 1, 0),
        (15, 6, 2, 1, 1),
        (18, 7, 2, 2, 2),
        (12, 6, 3, 1, 0),
        (21, 8, 3, 1, 1),
        (13, 6, 4, 2, 0),
        (19, 7, 6, 0, 0),
    )
    witness_pairs = sum(check_witness(*case) for case in cases)
    print(f"Verified {line_pairs:,} projective line pairs, {allocations:,} allocations,")
    print(f"and {witness_pairs:,} induced-witness pairs across {len(cases)} cases.")


if __name__ == "__main__":
    main()
