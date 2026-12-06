"""Check the one-cluster rank and cycle compression results by exact subset search."""

from collections import deque
from itertools import combinations, product
from math import gcd
from random import Random


def cycle_data(advance, m):
    """The first m states are the cycle, with advance acting by +1."""
    depth, phase = [], []
    for start in range(len(advance)):
        state = start
        steps = 0
        while state >= m and steps < len(advance):
            state = advance[state]
            steps += 1
        if state >= m:
            return None
        depth.append(steps)
        phase.append((state - steps) % m)
    return depth, phase


def apply_word(initial, word, advance):
    states = set(initial)
    for move in word:
        if move is None:
            states = {advance[state] for state in states}
        else:
            source, target = move
            if source in states:
                states.remove(source)
                states.add(target)
    return states


def build_word(advance, m, merges, data):
    depth, phase = data
    level = max(depth)
    outgoing = [[] for _ in advance]
    for edge in merges:
        outgoing[edge[0]].append(edge)

    access = {state: () for state in range(m)}
    queue = deque(access)
    while queue:
        state = queue.popleft()
        for move in [None, *outgoing[state]]:
            target = advance[state] if move is None else move[1]
            if target not in access:
                access[target] = access[state] + (move,)
                queue.append(target)

    rank = gcd(m, *(phase[v] - phase[u] for u, v in merges if u in access))
    if rank == m:
        return rank, level, (None,) * level

    excursions = []
    for start, path in access.items():
        extensions = [(start, ()), *[(v, ((start, v),)) for _, v in outgoing[start]]]
        for end, extra in extensions:
            word = path + extra + (None,) * depth[end]
            if not word:
                continue
            source = word[0][0]
            rotation = word.count(None)
            final = next(iter(apply_word([source], word, advance)))
            delta = (final - source - rotation) % m
            if delta:
                image = [(state + rotation + (delta if state == source else 0)) % m
                         for state in range(m)]
                assert all(apply_word([state], word, advance) == {image[state]}
                           for state in range(m))
                excursions.append((source, rotation, delta, word))

    assert gcd(m, *(delta for _, _, delta, _ in excursions)) == rank
    longest = max(len(word) for _, _, _, word in excursions)
    assert longest <= len(advance) - m + level + 1

    source, rotation, delta, word = excursions[0]
    duplicate = (source + rotation + delta) % m
    targets = (set(range(rank)) - {duplicate % rank}) | {duplicate}
    preimage = {state for state in range(m)
                if apply_word([state], word, advance) <= targets}
    assert len(preimage) == rank + 1
    suffix = word

    while len(preimage) < m:
        source, rotation, delta, word, point = next(
            (source, rotation, delta, word, point)
            for source, rotation, delta, word in excursions
            for point in range(m)
            if point not in preimage and (point + delta) % m in preimage
        )
        delay = (point - source - rotation) % m
        enlarged = {(state - rotation - delay) % m for state in preimage} | {source}
        assert len(enlarged) == len(preimage) + 1
        suffix = word + (None,) * delay + suffix
        preimage = enlarged

    bound = level + (m - rank) * longest + (m - rank - 1) * (m - 1)
    return rank, bound, (None,) * level + suffix


def subset_distances(initial, advance, merges):
    """Independent BFS using the action of each original letter."""
    initial = frozenset(initial)
    distance = {initial: 0}
    queue = deque([initial])
    while queue:
        states = queue.popleft()
        images = [frozenset(advance[state] for state in states)]
        images.extend((states - {u}) | {v} for u, v in merges if u in states)
        for image in images:
            if image not in distance:
                distance[image] = distance[states] + 1
                queue.append(image)
    return distance


def excursion_distances(advance, m, merges, phase):
    edges = [[(target, 0)] for target in advance]
    for u, v in merges:
        edges[u].append((v, (phase[v] - phase[u]) % m))

    queue = deque((state, 0, 0) for state in range(m))
    seen = set()
    terminal_lengths = {}
    while queue:
        state, delta, steps = queue.popleft()
        for target, change in edges[state]:
            total = (delta + change) % m
            if target < m:
                terminal_lengths.setdefault(total, steps + 1)
            elif (target, total) not in seen:
                seen.add((target, total))
                queue.append((target, total, steps + 1))
    return {delta: steps for delta, steps in terminal_lengths.items() if delta}


def verify_first_compression(advance, m, merges, data, rank):
    depth, phase = data
    lengths = excursion_distances(advance, m, merges, phase)
    distances = subset_distances(range(m), advance, merges)
    observed = min((length for image, length in distances.items()
                    if len(image) < m and max(image) < m), default=None)
    assert min(lengths.values(), default=None) == observed
    generated = m
    horizon = 0
    for delta in sorted(lengths, key=lengths.get):
        generated = gcd(generated, delta)
        if generated == rank:
            horizon = lengths[delta]
            break
    assert generated == rank
    assert horizon <= len(advance) - m + max(depth) + 1
    return horizon


def verify(advance, m, merges, data):
    predicted, bound, word = build_word(advance, m, merges, data)
    distances = subset_distances(range(len(advance)), advance, merges)
    observed = min(map(len, distances))
    shortest = min(length for image, length in distances.items() if len(image) == observed)
    assert predicted == observed, (advance, m, merges, predicted, observed)
    assert shortest <= len(word) <= bound
    assert len(apply_word(range(len(advance)), word, advance)) == observed
    horizon = verify_first_compression(advance, m, merges, data, predicted)
    verify_cycle_targets(m, max(data[0]), predicted, horizon, distances)
    if predicted == 1:
        n = len(advance)
        level = max(data[0])
        assert bound <= (m - 1) * (n - 1) + m * level <= (n - 1) ** 2


def verify_cycle_targets(m, level, rank, horizon, distances):
    for size in range(rank, m + 1):
        for states in combinations(range(m), size):
            observed = distances.get(frozenset(states))
            covers_residues = len({state % rank for state in states}) == rank
            assert (observed is not None) == covers_residues
            if covers_residues:
                assert observed <= level + (m - size) * (horizon + m - 1)


def exhaustive_cases():
    count = 0
    for n in range(1, 6):
        edges = [(u, v) for u in range(n) for v in range(n) if u != v]
        max_merges = len(edges) if n <= 4 else 2
        for m in range(1, n + 1):
            cycle = tuple((state + 1) % m for state in range(m))
            for tail in product(range(n), repeat=n - m):
                advance = cycle + tail
                data = cycle_data(advance, m)
                if data is None:
                    continue
                for size in range(max_merges + 1):
                    for merges in combinations(edges, size):
                        verify(advance, m, merges, data)
                        count += 1
    return count


def additional_cases():
    rng = Random(20261206)
    count = 0
    for n in range(6, 10):
        for m in range(1, n + 1):
            edges = [(u, v) for u in range(n) for v in range(n) if u != v]
            cycle = tuple((state + 1) % m for state in range(m))
            for _ in range(60):
                # A forest directed into the cycle, with no requirement on depth.
                advance = cycle + tuple(rng.randrange(state) for state in range(m, n))
                merges = rng.sample(edges, rng.randrange(len(edges) + 1))
                verify(advance, m, merges, cycle_data(advance, m))
                count += 1
    return count


def verify_sharp_family():
    count = 0
    for m in range(2, 11):
        for h in range(2, 11):
            if (h - 1) % m == 0:
                continue
            cycle = tuple((state + 1) % m for state in range(m))
            advance = cycle + (0,) + tuple(range(m, m + h - 1))
            merges = ((-h % m, m + h - 1), (m, m + h - 1))
            expected_rank = gcd(m, h - 1)
            distances = subset_distances(range(m), advance, merges)
            assert min(map(len, distances)) == expected_rank
            shortest_return = min(length for image, length in distances.items()
                                  if len(image) < m and max(image) < m)
            assert shortest_return == 2 * h + 1
            count += 1
    return count


if __name__ == "__main__":
    print(f"Exhaustive automata: {exhaustive_cases():,}")
    print(f"Seeded additional automata: {additional_cases():,}")
    print(f"Sharp family cycle-compression distances: {verify_sharp_family():,}")
