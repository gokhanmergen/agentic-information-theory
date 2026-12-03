#!/usr/bin/env python3
"""Certify the independence number of the strong cube of the pentagon."""

from itertools import product


def main() -> None:
    vertices = tuple(product(range(5), repeat=3))
    allowed = []
    for vertex in vertices:
        # Distinct vertices are nonadjacent in the strong cube exactly
        # when their difference is a pentagon nonedge in some coordinate.
        mask = sum(
            1 << j
            for j, other in enumerate(vertices)
            if any((x - y) % 5 in (2, 3) for x, y in zip(vertex, other))
        )
        allowed.append(mask)

    calls = 0

    def extend(candidates: int, need: int) -> tuple[int, ...] | None:
        nonlocal calls
        calls += 1
        if need == 0:
            return ()
        while candidates.bit_count() >= need:
            bit = candidates & -candidates
            candidates ^= bit
            j = bit.bit_length() - 1
            tail = extend(candidates & allowed[j], need - 1)
            if tail is not None:
                return (j,) + tail
        return None

    # Translation by any word preserves the graph, so a nonempty
    # independent set can be searched after moving one vertex to zero.
    witness = extend(allowed[0], 9)
    if witness is None:
        raise ArithmeticError("size-ten independent set missing")
    if extend(allowed[0], 10) is not None:
        raise ArithmeticError("size-eleven independent set found")
    print("PASS: exact strong-cube independence number 10")
    print("Witness:", [vertices[j] for j in (0,) + witness])
    print(f"Search calls: {calls:,}")


if __name__ == "__main__":
    main()
