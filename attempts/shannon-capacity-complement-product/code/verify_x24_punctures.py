"""Exact checks for the four-part graph and all 20- and 21-vertex X24 punctures."""
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path

# Rows are the paired groups A, D and B, C. Columns are the common indices.
GROUPS = (
    (18, 3, 4, 5, 6, 7),
    (0, 19, 23, 22, 21, 20),
    (1, 13, 9, 10, 11, 12),
    (2, 8, 14, 15, 16, 17),
)
GRAPH6 = r"WsaCC@OIHHCSGWK?H@yGmOep@\B???^AC]AEFPA_uOcAyCO"
VERTICES = tuple(range(24))
FIRST = (0, 1, 2, 18)
SECOND = (0, 1, 3, 8)


def bitset(indices):
    return sum(1 << index for index in indices)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def graph6_edges(encoded):
    size = ord(encoded[0]) - 63
    digits = (ord(char) - 63 for char in encoded[1:])
    flags = ((digit >> shift) & 1 for digit in digits for shift in range(5, -1, -1))
    return {(i, j) for j in range(size) for i in range(j) if next(flags)}


def adjacent(left, right):
    group, index = left
    other_group, other_index = right
    if group == other_group:
        return False
    return (index != other_index) if group // 2 == other_group // 2 else (index == other_index)


def automorphisms():
    for swap_pairs, swap_first, swap_second in product(range(2), repeat=3):
        pairs = [(0, 1)[::(-1)**swap_first], (2, 3)[::(-1)**swap_second]]
        group_map = pairs[swap_pairs] + pairs[1 - swap_pairs]
        for columns in permutations(range(6)):
            perm = [None] * len(VERTICES)
            for group, index in product(range(4), range(6)):
                perm[GROUPS[group][index]] = GROUPS[group_map[group]][columns[index]]
            yield perm


def orbit(deleted, automorphism_group):
    return {tuple(sorted(perm[vertex] for vertex in deleted)) for perm in automorphism_group}


def neighborhood_rules(neighbors, edge_number):
    rules = []
    for basis in neighbors:
        outside = sorted(set(VERTICES) - basis)
        assert len(basis) == 7
        assert all(v not in neighbors[u] for u, v in combinations(basis, 2))
        required = [
            (1 << v, bitset(edge_number(v, t) for t in basis & neighbors[v]))
            for v in outside
        ]
        conflicts = []
        for u, v in combinations(outside, 2):
            common = basis & neighbors[u] & neighbors[v]
            if v not in neighbors[u] and len(common) == 1:
                t, = common
                conflicts.append(((1 << u) | (1 << v), edge_number(u, t), edge_number(v, t)))
        rules.append((bitset(basis), required, conflicts))
    return rules


def surviving_rules(deleted, rules, edge_count):
    required = set()
    conflicts = [0] * edge_count
    for basis, local_required, local_conflicts in rules:
        if deleted & basis:
            continue
        required.update(choices for vertex, choices in local_required if not deleted & vertex)
        for ends, i, j in local_conflicts:
            if not deleted & ends:
                conflicts[i] |= 1 << j
                conflicts[j] |= 1 << i
    return required, conflicts


def has_transversal(required, conflicts):
    if not required:
        return True
    for chosen in bits(min(required, key=lambda mask: (mask.bit_count(), mask))):
        next_required = {mask & ~conflicts[chosen] for mask in required if not mask & (1 << chosen)}
        if has_transversal(next_required, conflicts):
            return True
    return False


def submasks(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask


def support_feasible(neighbors, deleted, basis):
    """Allow cancellation with two or more nonzero summands over an arbitrary field."""
    assert all(v not in neighbors[u] for u, v in combinations(basis, 2))
    outside = sorted(set(VERTICES) - set(deleted) - set(basis))
    free_coordinate = 1 << len(basis)
    allowed = {
        v: free_coordinate | bitset(i for i, t in enumerate(basis) if t in neighbors[v])
        for v in outside
    }
    domains = {
        v: [(row, col) for row, col in product(submasks(allowed[v]), repeat=2) if row & col]
        for v in outside
    }
    nonedges = {v: [u for u in outside if v != u and u not in neighbors[v]] for v in outside}
    compatible = {}
    for v in outside:
        for u in nonedges[v]:
            common = allowed[u] & allowed[v]
            grouped = {}
            for index, (row, col) in enumerate(domains[v]):
                key = row & common, col & common
                grouped[key] = grouped.get(key, 0) | (1 << index)
            by_support = {}
            for row, col in domains[u]:
                key = row & common, col & common
                if key not in by_support:
                    by_support[key] = sum(
                        mask for (other_row, other_col), mask in grouped.items()
                        if (other_row & key[1]).bit_count() != 1
                        and (other_col & key[0]).bit_count() != 1
                    )
            compatible[v, u] = [by_support[row & common, col & common] for row, col in domains[u]]

    def search(current, changed):
        while changed:
            u = changed.pop()
            for v in nonedges[u]:
                mask = current[v]
                possible = 0
                for option in bits(current[u]):
                    possible |= compatible[v, u][option]
                    if possible & mask == mask:
                        break
                new_mask = mask & possible
                if not new_mask:
                    return False
                if new_mask != mask:
                    current[v] = new_mask
                    changed.add(v)
        unsettled = [(mask.bit_count(), v) for v, mask in current.items() if mask.bit_count() > 1]
        if not unsettled:
            return True
        _, v = min(unsettled)
        for option in bits(current[v]):
            branch = current.copy()
            branch[v] = 1 << option
            if search(branch, {v}):
                return True
        return False

    return search({v: (1 << len(domains[v])) - 1 for v in outside}, set(outside))


def positive_definite(matrix):
    remaining = [[Fraction(value) for value in row] for row in matrix]
    for k in range(len(remaining)):
        pivot = remaining[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(remaining)):
            ratio = remaining[i][k] / pivot
            for j in range(i, len(remaining)):
                remaining[j][i] -= ratio * remaining[j][k]
            # Store the Schur complement in the lower triangle.
    return True


def check_theta_certificate(neighbors, deleted, entries, on_complement):
    vertices = [v for v in VERTICES if v not in deleted]
    n = len(vertices)
    supported = [
        (i, j) for i, j in combinations(range(n), 2)
        if (vertices[j] in neighbors[vertices[i]]) == on_complement
    ]
    assert len(entries) == n + len(supported)
    matrix = [[0] * n for _ in range(n)]
    for i, diagonal in enumerate(entries[:n]):
        matrix[i][i] = diagonal
    for (i, j), weight in zip(supported, entries[n:]):
        matrix[i][j] = matrix[j][i] = weight
    assert positive_definite(matrix)
    return Fraction(sum(map(sum, matrix)), sum(entries[:n]))


def field_rank(matrix, prime):
    rows = [[value % prime for value in row] for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][j], -1, prime)
        for i in range(rank + 1, len(rows)):
            multiplier = rows[i][j] * inverse
            if multiplier:
                for col in range(j, len(rows[0])):
                    rows[i][col] = (rows[i][col] - multiplier * rows[rank][col]) % prime
        rank += 1
    return rank


def characteristic_fit(m):
    # Group numbers in the formula are A, B, C, D.
    rows = []
    columns = []
    for group in range(3):
        for i in range(m):
            unit = tuple(int(j == i) for j in range(m))
            rows.append(unit + ((0, 0), (1, 0), (0, 1))[group])
            columns.append(unit + ((0, 0), (0, -1), (-1, 0))[group])
    for i in range(m):
        tail = tuple(-int(j != i) for j in range(m))
        rows.append(tail + (-1, -1))
        columns.append(tail + (1, 1))
    return [[sum(a * b for a, b in zip(row, col)) for col in columns] for row in rows]


def verify_characteristic_fits():
    count = 0
    for m in range(5, 18):
        vertices = list(product(range(4), range(m)))
        adjacency_fit = [[int(u == v) - int(adjacent(u, v)) for v in vertices] for u in vertices]
        ordered = [(group, index) for group in (0, 2, 3, 1) for index in range(m)]
        special = characteristic_fit(m)
        for prime in (2, 3, 5, 7, 11, 13):
            matrix, labels, rank = (
                (special, ordered, m + 2) if (m - 4) % prime == 0
                else (adjacency_fit, vertices, m + 3)
            )
            assert all(
                matrix[i][j] % prime == int(u == v)
                for i, u in enumerate(labels) for j, v in enumerate(labels)
                if u == v or not adjacent(u, v)
            )
            assert field_rank(matrix, prime) == rank
            count += 1
    return count


def main():
    edges = graph6_edges(GRAPH6)
    positions = {v: (g, i) for g, group in enumerate(GROUPS) for i, v in enumerate(group)}
    assert edges == {(u, v) for u, v in combinations(VERTICES, 2)
                     if adjacent(positions[u], positions[v])}
    assert set(FIRST) == {group[0] for group in GROUPS}
    neighbors = [set() for _ in VERTICES]
    edge_indices = {edge: i for i, edge in enumerate(sorted(edges))}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)

    group = list(automorphisms())
    rules = neighborhood_rules(neighbors, lambda u, v: edge_indices[min(u, v), max(u, v)])
    core_orbit = orbit(FIRST, group)
    second_orbit = orbit(SECOND, group)
    assert len(core_orbit) == 6 and len(second_orbit) == 60 and not (core_orbit & second_orbit)
    assert not support_feasible(neighbors, SECOND, (2, 14, 15, 19, 20, 21))

    # Every 5-cycle here is induced because any chord makes a triangle.
    assert all(not (neighbors[u] & neighbors[v]) for u, v in edges)
    cycles = [bitset(c) for c in combinations(VERTICES, 5)
              if all(len(neighbors[v].intersection(c)) == 2 for v in c)]
    for deleted in combinations(VERTICES, 4):
        mask = bitset(deleted)
        assert any(not (cycle & mask) for cycle in cycles)
        required, conflicts = surviving_rules(mask, rules, len(edges))
        if deleted in core_orbit or deleted in second_orbit:
            assert not required
        else:
            assert required and not has_transversal(required, conflicts)
    assert all(any(not bitset(neighborhood) & bitset(deleted) for neighborhood in neighbors)
               for deleted in combinations(VERTICES, 3))

    certificates = json.loads(Path(__file__).with_name("x24_theta_certificates.json").read_text())
    seen = {3: set(), 4: set()}
    for deleted, entries in certificates["complement"]:
        size = len(deleted)
        assert check_theta_certificate(neighbors, deleted, entries, True) >= Fraction(24 - size, 8)
        current_orbit = orbit(deleted, group)
        assert not (current_orbit & seen[size])
        seen[size].update(current_orbit)
    for size in (3, 4):
        assert seen[size] == set(combinations(VERTICES, size))

    deleted, entries = certificates["graph"]
    assert tuple(deleted) == SECOND
    assert check_theta_certificate(neighbors, deleted, entries, False) >= Fraction(20, 3)
    count = verify_characteristic_fits()
    print(f"Verified {count} fitting matrices, all 10,626 four-vertex deletions, "
          "and 39 positive-definite theta certificates.")


if __name__ == "__main__":
    main()
