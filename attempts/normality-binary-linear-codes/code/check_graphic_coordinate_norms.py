"""Compare optimal ear decompositions with exact syndrome distances on small graphs."""

from collections import deque
from functools import lru_cache
from itertools import combinations, permutations


def distances(columns, order):
    """Minimum weights of edge sets with each boundary (last vertex implicit)."""
    dist = [-1] * (1 << (order - 1))
    dist[0] = 0
    queue = deque([0])
    while queue:
        current = queue.popleft()
        for column in columns:
            target = current ^ column
            if dist[target] == -1:
                dist[target] = dist[current] + 1
                queue.append(target)
    return dist


def ear_table(order, edges):
    """Map graph to (minimum sum of half-length floors, union of optimal even ears)."""
    bit = {edge: 1 << i for i, edge in enumerate(edges)}
    ears = set()
    for size in range(2, order + 1):
        for path in permutations(range(order), size):
            support = sum(1 << v for v in path)
            ends = (1 << path[0]) | (1 << path[-1])
            mask = sum(bit[tuple(sorted(pair))] for pair in zip(path, path[1:]))
            ears.add((mask, support, ends))
            if size >= 3:
                closing = bit[tuple(sorted((path[0], path[-1])))]
                ears.add((mask | closing, support, 0))

    table = {}
    used_vertices = {}
    for mask, support, ends in ears:
        if ends == 0:
            size = mask.bit_count()
            table[mask] = (size // 2, mask if size % 2 == 0 else 0)
            used_vertices[mask] = support

    @lru_cache(None)
    def extensions(vertices):
        choices = []
        for ear, support, ends in ears:
            overlap = vertices & support
            if (ends and overlap == ends) or (not ends and overlap.bit_count() == 1):
                choices.append((ear, support))
        return choices

    # Adding edges strictly increases the mask, so this is a topological order.
    for mask in range(1, 1 << len(edges)):
        if mask not in table:
            continue
        cost, even_union = table[mask]
        vertices = used_vertices[mask]
        for ear, support in extensions(vertices):
            if ear & mask:
                continue
            new_mask = mask | ear
            length = ear.bit_count()
            candidate = cost + length // 2
            eligible = even_union | (ear if length % 2 == 0 else 0)
            previous = table.get(new_mask)
            if previous is None or candidate < previous[0]:
                table[new_mask] = (candidate, eligible)
                used_vertices[new_mask] = vertices | support
            elif candidate == previous[0]:
                table[new_mask] = (candidate, eligible | previous[1])
    return table


def check(order):
    edges = list(combinations(range(order), 2))
    syndrome_mask = (1 << (order - 1)) - 1
    columns = [((1 << u) | (1 << v)) & syndrome_mask for u, v in edges]
    table = ear_table(order, edges)

    @lru_cache(None)
    def graph_dist(mask):
        return distances([c for i, c in enumerate(columns) if mask >> i & 1], order)

    graphs = even = odd = mixed = 0
    for mask in range(1, 1 << len(edges)):
        full = graph_dist(mask)
        if -1 in full:
            continue
        indices = [i for i in range(len(edges)) if mask >> i & 1]
        if any(-1 in graph_dist(mask ^ (1 << i)) for i in indices):
            continue
        graphs += 1
        radius = max(full)
        cost, even_union = table[mask]
        assert cost == radius
        observed = set()
        for i in indices:
            without = graph_dist(mask ^ (1 << i))
            col = columns[i]
            norm = 1 + max(d + without[s ^ col] for s, d in enumerate(without))
            assert norm == 2 * radius + int(not (even_union & (1 << i)))
            observed.add(norm)
            if norm % 2:
                odd += 1
            else:
                even += 1

            # In the subdivided graph keep the new vertex in the syndrome and
            # still omit the original last vertex. Both replacement edges touch it.
            u, v = edges[i]
            new_bit = 1 << (order - 1)
            subdivided = [columns[j] for j in indices if j != i]
            subdivided += [new_bit | ((1 << w) & syndrome_mask) for w in (u, v)]
            assert norm == radius + max(distances(subdivided, order + 1))
        mixed += len(observed) == 2
    return graphs, even, odd, mixed


if __name__ == "__main__":
    for order in range(3, 7):
        print(order, *check(order), flush=True)
