"""Exact checks for the cyclic-image characterization and length bounds."""

from collections import deque
from itertools import combinations, product
from math import gcd, lcm
from random import Random


def image(states, word, letters):
    for letter in word:
        states = frozenset(letters[letter][x] for x in states)
    return states


def cycle_data(a):
    cyclic = frozenset(range(len(a)))
    depth = 0
    while image(cyclic, (0,), (a,)) != cyclic:
        cyclic = image(cyclic, (0,), (a,))
        depth += 1
    cycles = []
    remaining = set(cyclic)
    while remaining:
        start = min(remaining)
        cycle = [start]
        while a[cycle[-1]] != start:
            cycle.append(a[cycle[-1]])
        cycles.append(tuple(cycle))
        remaining.difference_update(cycle)
    cycle_of = {x: i for i, cycle in enumerate(cycles) for x in cycle}
    return cyclic, depth, cycles, cycle_of


def excursion_words(a, merges, cyclic, cycles, cycle_of, limit):
    outgoing = [[] for _ in a]
    for index, (source, target) in enumerate(merges, start=1):
        outgoing[source].append((index, target))
    for source, target in enumerate(a):
        outgoing[source].append((0, target))

    # The translated source depends only on the count of a-letters
    # modulo the length of the cycle containing the source.
    witnesses = {}
    for start in sorted(cyclic):
        source_cycle = cycles[cycle_of[start]]
        period = len(source_cycle)
        phase = source_cycle.index(start)
        pending = deque([(start, 0, ())])
        seen = {(start, 0)}
        while pending:
            x, count, word = pending.popleft()
            if len(word) == limit:
                continue
            for index, y in outgoing[x]:
                step = word + (index,)
                residue = (count + (index == 0)) % period
                if y in cyclic:
                    rotated_start = source_cycle[(phase + residue) % period]
                    if rotated_start != y:
                        witnesses.setdefault((rotated_start, y), step)
                elif (y, residue) not in seen:
                    seen.add((y, residue))
                    pending.append((y, residue, step))
    return witnesses


def translations(a, arc, length):
    source, target = arc
    for _ in range(length):
        yield source, target
        source, target = a[source], a[target]


def components(vertices, arcs):
    reach = {x: {x} for x in vertices}
    for x, y in arcs:
        reach[x].add(y)
    for middle in vertices:
        for x in vertices:
            if middle in reach[x]:
                reach[x].update(reach[middle])
    blocks = sorted({tuple(sorted(y for y in reach[x] if x in reach[y]))
                     for x in vertices})
    terminal = [block for block in blocks if reach[block[0]] == set(block)]
    return blocks, terminal


def construct(cyclic, initial, initial_word, stages, budget, a, letters):
    current = frozenset(initial)
    word = initial_word
    for block, arcs in stages:
        while not block <= current:
            for arc, excursion in arcs:
                for t, (source, target) in enumerate(translations(a, arc, budget + 1)):
                    if source not in current and target in current:
                        prefix = excursion + (0,) * t
                        expanded = frozenset(x for x in cyclic
                                             if next(iter(image((x,), prefix, letters)))
                                             in current)
                        assert len(expanded) == len(current) + 1
                        assert len(expanded & block) == len(current & block) + 1
                        word = prefix + word
                        current = expanded
                        break
                else:
                    continue
                break
            else:
                raise AssertionError(("no extension", a, block, current, arcs))
    assert current == cyclic
    return word


def subset_search(full, letters):
    pending = deque([full])
    distances = {full: 0}
    while pending:
        states = pending.popleft()
        for index in range(len(letters)):
            following = image(states, (index,), letters)
            if following not in distances:
                distances[following] = distances[states] + 1
                pending.append(following)
    return distances


def verify(a, merges, all_targets):
    full = frozenset(range(len(a)))
    cyclic, depth, cycles, cycle_of = cycle_data(a)
    m = len(cyclic)
    limit = len(a) - m + depth + 1
    budget = m - (2 if len(cycles) > 1 else 1)
    letters = (a,) + tuple(tuple(target if x == source else x for x in full)
                            for source, target in merges)
    short = excursion_words(a, merges, cyclic, cycles, cycle_of, limit)
    unrestricted = excursion_words(a, merges, cyclic, cycles, cycle_of, None)

    def phase_arcs(witnesses):
        for arc in witnesses:
            p, q = (len(cycles[cycle_of[x]]) for x in arc)
            yield from translations(a, arc, lcm(p, q))

    _, sinks = components(cyclic, phase_arcs(short))
    _, long_sinks = components(cyclic, phase_arcs(unrestricted))
    assert sinks == long_sinks
    rank = len(sinks)

    coarse = {(cycle_of[x], cycle_of[y]) for x, y in short}
    assert coarse == {(cycle_of[x], cycle_of[y]) for x, y in unrestricted}
    _, terminal = components(tuple(range(len(cycles))), coarse)
    stages = []
    done = set()
    for block in terminal:
        done.update(block)
        states = frozenset(x for i in block for x in cycles[i])
        stages.append((states, [(arc, w) for arc, w in short.items()
                                if arc[0] in states and arc[1] in states]))
    while len(done) < len(cycles):
        arc, witness = next((arc, w) for arc, w in short.items()
                            if cycle_of[arc[0]] not in done and cycle_of[arc[1]] in done)
        index = cycle_of[arc[0]]
        stages.append((frozenset(cycles[index]), [(arc, witness)]))
        done.add(index)

    exact = subset_search(full, letters)
    assert min(map(len, exact)) == rank
    reached_cyclic = {states for states in exact if states <= cyclic}
    targets = {frozenset(items) for size in range(rank, m + 1)
               for items in combinations(sorted(cyclic), size)
               if all(not set(items).isdisjoint(block) for block in sinks)}
    assert reached_cyclic == targets
    initial = frozenset(block[0] for block in sinks)
    if rank == m:
        word = (0,) * depth
    else:
        sink_states = set().union(*sinks)
        (source, target), prefix = next((arc, w) for arc, w in short.items()
                                        if arc[1] in sink_states)
        initial = frozenset(target if target in block else block[0] for block in sinks)
        assert source not in initial
        preimage = frozenset(x for x in cyclic if next(iter(image((x,), prefix, letters)))
                             in initial)
        assert len(preimage) == rank + 1
        word = (0,) * depth + construct(cyclic, preimage, prefix, stages,
                                        budget, a, letters)
        assert len(word) <= depth + (m - rank) * limit + (m - rank - 1) * budget
    assert image(full, word, letters) == initial
    assert exact[initial] <= len(word)
    if rank == 1:
        assert len(word) <= (len(a) - 1) ** 2
    checked = 1
    for target in targets if all_targets else (initial,):
        word = (0,) * depth + construct(cyclic, target, (), stages, budget, a, letters)
        assert image(full, word, letters) == target
        assert len(word) <= depth + (m - len(target)) * (limit + budget)
        checked += 1
    return checked, len(targets)


def verify_couplings():
    count = 0
    for p, q in product(range(1, 31), repeat=2):
        g = gcd(p, q)
        u, v = p // g, q // g
        edges = {}
        for i, j in product(range(u), range(v)):
            distance = i * v - j * u
            overlap = min((i + 1) * v, (j + 1) * u) - max(i * v, j * u)
            if overlap > 0:
                s = distance + v - 1
                assert s not in edges
                edges[s] = overlap
        assert set(edges) == set(range(u + v - 1))
        arcs = {((s % u, 0), (s % v, 1)) for s in edges}
        vertices = tuple((i, side) for side, size in enumerate((u, v)) for i in range(size))
        _, terminal = components(vertices, arcs | {(y, x) for x, y in arcs})
        assert len(terminal) == 1
        assert all(sum(weight for s, weight in edges.items() if s % u == i) == v
                   for i in range(u))
        assert all(sum(weight for s, weight in edges.items() if s % v == j) == u
                   for j in range(v))
        count += 1
    return count


def cases():
    for n in range(1, 5):
        edges = [(x, y) for x, y in product(range(n), repeat=2) if x != y]
        maximum = len(edges) if n < 4 else 2
        for a in product(range(n), repeat=n):
            for k in range(maximum + 1):
                for merges in combinations(edges, k):
                    yield a, merges, True

    random = Random(20261208)
    for n in range(5, 10):
        edges = [(x, y) for x, y in product(range(n), repeat=2) if x != y]
        for index in range(240):
            if index % 2 == 0:
                # Force two cycles and allow a nonempty transient part.
                p = random.randrange(1, n - 1)
                q = random.randrange(1, n - p)
                mapping = tuple((x + 1) % p for x in range(p))
                mapping += tuple(p + (x + 1) % q for x in range(q))
                mapping += tuple(random.randrange(x) for x in range(p + q, n))
            else:
                mapping = tuple(random.randrange(n) for _ in range(n))
            merges = tuple(random.sample(edges, random.randrange(0, n + 5)))
            yield mapping, merges, False


def main():
    automata = words = targets = 0
    for a, merges, all_targets in cases():
        new_words, new_targets = verify(a, merges, all_targets)
        automata += 1
        words += new_words
        targets += new_targets
    p, q = 3, 4
    assert min(t for t in range(lcm(p, q)) if t % p == 2 and t % q == 3) == 11
    print(f"{automata:,} automata, {targets:,} reachable cyclic images, "
          f"{words:,} constructed words, and {verify_couplings():,} period pairs")


if __name__ == "__main__":
    main()
