#!/usr/bin/env python3
"""Exact finite checks for the type-graph computability reductions."""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, size - 1):
            yield (first,) + tail


def type_size(counts):
    return factorial(sum(counts)) // prod(factorial(count) for count in counts)


def padded_type(counts, n, k):
    rounded = [(count + k - 1) // k for count in counts]
    assert sum(rounded) <= n
    rounded[0] += n - sum(rounded)
    assert all(k * value >= count for value, count in zip(rounded, counts))
    return tuple(rounded)


def type_classes(d, length):
    classes = defaultdict(list)
    for word in product(range(d), repeat=length):
        counts = tuple(word.count(letter) for letter in range(d))
        classes[counts].append(word)
    return classes


def confusable(u, v, edges):
    return all(x == y or (x, y) in edges for x, y in zip(u, v))


def adjacency(words, edges):
    return [
        sum(1 << j for j, v in enumerate(words) if i != j and confusable(u, v, edges))
        for i, u in enumerate(words)
    ]


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independence_number(graph):
    @cache
    def search(mask):
        if not mask:
            return 0
        v = max(vertices(mask), key=lambda u: (graph[u] & mask).bit_count())
        if not graph[v] & mask:
            return mask.bit_count()
        remainder = mask ^ (1 << v)
        return max(search(remainder), 1 + search(remainder & ~graph[v]))

    return search((1 << len(graph)) - 1)


def chromatic_number(graph):
    order = sorted(range(len(graph)), key=lambda v: graph[v].bit_count(), reverse=True)

    def can_color(position, classes, limit):
        if position == len(order):
            return True
        v = order[position]
        for i, members in enumerate(classes):
            if not graph[v] & members:
                updated = classes[:i] + (members | (1 << v),) + classes[i + 1 :]
                if can_color(position + 1, updated, limit):
                    return True
        return len(classes) < limit and can_color(position + 1, classes + (1 << v,), limit)

    return next(limit for limit in range(1, len(graph) + 1) if can_color(0, (), limit))


def check_counts():
    checked = 0
    for d in range(1, 6):
        for n in range(d, 8):
            types = comb(n + d - 1, d - 1)
            for k in range(1, 5):
                for counts in compositions((n - d + 1) * k, d):
                    a = padded_type(counts, n, k)
                    scaled = tuple(k * count for count in a)
                    assert type_size(scaled) <= (types * type_size(a)) ** k
                    checked += 1
    return checked


def check_packing(d, edges, n, k):
    old_length = (n - d + 1) * k
    old_classes = type_classes(d, old_length)
    blocks = type_classes(d, n)
    block_independence = {}
    for counts, words in old_classes.items():
        a = padded_type(counts, n, k)
        scaled = tuple(k * count for count in a)
        if a not in block_independence:
            block_words = [sum(profile, ()) for profile in product(blocks[a], repeat=k)]
            block_independence[a] = independence_number(adjacency(block_words, edges))
        alpha_old = independence_number(adjacency(words, edges))
        assert alpha_old * type_size(a) ** k <= block_independence[a] * type_size(scaled)
    return len(old_classes)


def check_coloring(d, edges, n, k):
    full = list(product(range(d), repeat=n * k))
    blocks = type_classes(d, n)
    palettes = 0
    for profile in product(blocks.values(), repeat=k):
        words = [sum(parts, ()) for parts in product(*profile)]
        palettes += chromatic_number(adjacency(words, edges))
    assert chromatic_number(adjacency(full, edges)) <= palettes


def check_cayley(d, edges, n):
    group = list(permutations(range(n)))
    neighbors_checked = 0
    for words in type_classes(d, n).values():
        base = words[0]
        orbit = {g: tuple(base[i] for i in g) for g in group}
        generators = {g for g in group if orbit[g] != base and confusable(orbit[g], base, edges)}
        identity = group[0]
        component = {identity}
        queue = [identity]
        for g in queue:
            for s in generators:
                h = tuple(s[i] for i in g)
                if h not in component:
                    component.add(h)
                    queue.append(h)
        projected_component = {orbit[g] for g in component}
        word_component = {base}
        queue_words = [base]
        for u in queue_words:
            for v in words:
                if v not in word_component and confusable(u, v, edges):
                    word_component.add(v)
                    queue_words.append(v)
        assert projected_component == word_component

        for g in group:
            inverse = tuple(g.index(i) for i in range(n))
            for h in group:
                relative = tuple(h[i] for i in inverse)
                assert (relative in generators) == (
                    orbit[g] != orbit[h] and confusable(orbit[g], orbit[h], edges)
                )
                neighbors_checked += 1
    return neighbors_checked


def main():
    packing = coloring = cayley = 0
    for d in range(1, 4):
        pairs = list(combinations(range(d), 2))
        for choices in product((False, True), repeat=len(pairs)):
            edges = {edge for use, edge in zip(choices, pairs) if use}
            edges |= {(v, u) for u, v in edges}
            for n in range(d, 4):
                for k in (1, 2):
                    packing += check_packing(d, edges, n, k)
            for n, k in ((1, 2), (2, 1), (3, 1)):
                check_coloring(d, edges, n, k)
                coloring += 1
            for n in range(1, 5):
                cayley += check_cayley(d, edges, n)
    print(f"Verified {check_counts()} padding/density cases, {packing} packing inequalities,")
    print(f"{coloring} coloring inequalities, and {cayley} Cayley adjacency checks.")


if __name__ == "__main__":
    main()
