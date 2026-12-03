#!/usr/bin/env python3
"""Check the interval formula against subset-automaton BFS using integers."""

from collections import deque
from itertools import product
from math import gcd


def rotate(mask, n):
    return ((mask << 1) & ((1 << n) - 1)) | (mask >> (n - 1))


def merge(mask, n, step, position):
    if mask & (1 << position):
        return (mask ^ (1 << position)) | (1 << ((position + step) % n))
    return mask


def reverse_rank_distances(n, step, positions):
    full = (1 << n) - 1
    predecessors = [[] for _ in range(full + 1)]
    levels = [[] for _ in range(n + 1)]
    for mask in range(1, full + 1):
        levels[mask.bit_count()].append(mask)
        predecessors[rotate(mask, n)].append(mask)
        for position in positions:
            predecessors[merge(mask, n, step, position)].append(mask)
    distances = {}
    for rank in range(1, n + 1):
        distance = {mask: 0 for mask in levels[rank]}
        queue = deque(distance)
        while queue:
            target = queue.popleft()
            for source in predecessors[target]:
                if source not in distance:
                    distance[source] = distance[target] + 1
                    queue.append(source)
        distances[rank] = distance
    return distances


def orbit_schedule(n, step, positions, orbits):
    delay = [min((p - x) % n for p in positions) for x in range(n)]
    schedules = {}
    for orbit in orbits:
        for first in orbit:
            events = []
            rotations = 0
            state = first
            while True:
                schedules[first, state] = tuple(events)
                rotations += delay[(state + rotations) % n]
                events.append((rotations, (state + rotations) % n))
                state = (state + step) % n
                if state == first:
                    break
    return schedules


def orbit_partitions(orbit):
    for mask in range(1, 1 << len(orbit)):
        cuts = [i for i in range(len(orbit)) if mask & (1 << i)]
        ends = cuts[1:] + cuts[:1]
        yield tuple((orbit[i], orbit[j - 1]) for i, j in zip(cuts, ends))


def interval_profile(mask, orbits, schedules):
    occupied = [tuple(x for x in orbit if mask & (1 << x)) for orbit in orbits]
    orbit_cuts = [orbit_partitions(orbit) for orbit in occupied if orbit]
    best = {}
    for partition in product(*orbit_cuts):
        blocks = [schedules[block] for orbit in partition for block in orbit]
        rotations = max((block[-1][0] for block in blocks if block), default=0)
        length = rotations + sum(map(len, blocks))
        rank = len(blocks)
        if rank not in best or length < best[rank][0]:
            best[rank] = (length, blocks)
    return best


def check_witness(mask, n, step, blocks, length, rank):
    # Sorting by rotation count retains the within-block order at tied times.
    events = sorted((event for block in blocks for event in block),
                    key=lambda event: event[0])
    rotations = 0
    for time, position in events:
        for _ in range(time - rotations):
            mask = rotate(mask, n)
        rotations = time
        assert mask & (1 << position)
        mask = merge(mask, n, step, position)
    assert rotations + len(events) == length
    assert mask.bit_count() == rank


def check_interval_formula():
    instance_count = 0
    rank_checks = 0
    witness_checks = 0
    for n in range(2, 8):
        full = (1 << n) - 1
        for step in range(1, n):
            g = gcd(n, step)
            orbits = [tuple((j + k * step) % n for k in range(n // g))
                      for j in range(g)]
            for positions_mask in range(1, full + 1):
                positions = [j for j in range(n) if positions_mask & (1 << j)]
                distances = reverse_rank_distances(n, step, positions)
                schedules = orbit_schedule(n, step, positions, orbits)
                instance_count += 1
                if len(positions) == 1:
                    expected = n - 1 + (n // g - 2) * (n - step)
                    assert distances[g][full] == expected
                for initial in range(1, full + 1):
                    profile = interval_profile(initial, orbits, schedules)
                    for rank in range(1, initial.bit_count() + 1):
                        answer = profile.get(rank)
                        length = None if answer is None else answer[0]
                        assert length == distances[rank].get(initial), (
                            n, step, positions, initial, rank, length)
                        rank_checks += 1
                        if answer is not None:
                            check_witness(initial, n, step, answer[1], length, rank)
                            witness_checks += 1
    return instance_count, rank_checks, witness_checks


def check_cerny_profile():
    rank_checks = 0
    for n in range(2, 17):
        full = (1 << n) - 1
        seen = {full}
        first_distance = {}
        queue = deque([(full, 0)])
        while queue:
            mask, distance = queue.popleft()
            first_distance.setdefault(mask.bit_count(), distance)
            for target in (rotate(mask, n), merge(mask, n, 1, n - 1)):
                if target not in seen:
                    seen.add(target)
                    queue.append((target, distance + 1))
        assert first_distance[n] == 0
        for rank in range(1, n):
            k = n - rank
            q = (k + rank - 1) // rank
            t = rank * q - k
            expected = k + (n - 1) * (q - 1) + (rank - t - 1) * (q + 1)
            assert first_distance[rank] == expected, (n, rank, expected)
        rank_checks += n
    return rank_checks


if __name__ == "__main__":
    count, ranks, witnesses = check_interval_formula()
    print(f"Interval formula: {count:,} automata and {ranks:,} rank distances")
    print(f"Constructed optimal words: {witnesses:,} exact checks")
    print(f"Classical Černý formula: {check_cerny_profile():,} rank distances")
