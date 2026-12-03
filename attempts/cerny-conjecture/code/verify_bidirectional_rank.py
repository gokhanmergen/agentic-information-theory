#!/usr/bin/env python3
"""Verify the two-direction rank formula and extremal reset thresholds."""

from collections import deque
from itertools import product
from math import gcd

from verify_rank_profile import merge, orbit_partitions, orbit_schedule, rotate


def rank_distances(initial, images):
    """Independent breadth-first search in the subset automaton."""
    distances = {}
    seen = {initial}
    queue = deque([(initial, 0)])
    while queue:
        mask, length = queue.popleft()
        distances.setdefault(mask.bit_count(), length)
        for target in images[mask]:
            if target not in seen:
                seen.add(target)
                queue.append((target, length + 1))
    return distances


def transition_table(n, step, forward, backward):
    letters = tuple((step, p) for p in forward) + tuple((-step, p) for p in backward)
    return [
        (rotate(mask, n), *(merge(mask, n, delta, p) for delta, p in letters))
        for mask in range(1 << n)
    ]


def block_schedules(n, step, orbits, forward, backward):
    directions = {
        delta: orbit_schedule(n, delta, positions, orbits) if positions else {}
        for delta, positions in [(step, forward), (-step, backward)]
    }
    schedules = {}
    for orbit in orbits:
        for start in orbit:
            arc = []
            for span in range(len(orbit)):
                end = (start + span * step) % n
                arc.append(end)
                best = None
                for meeting in arc:
                    left = () if start == meeting else directions[step].get((start, meeting))
                    right = () if end == meeting else directions[-step].get((end, meeting))
                    if left is None or right is None:
                        continue
                    events = tuple((time, step, p) for time, p in left)
                    events += tuple((time, -step, p) for time, p in right)
                    rotations = max((event[0] for event in events), default=0)
                    if best is None or rotations < best[0]:
                        best = (rotations, events)
                schedules[start, end] = best
    return schedules


def predicted_profile(initial, orbits, schedules):
    occupied = [tuple(x for x in orbit if initial & (1 << x)) for orbit in orbits]
    choices = [orbit_partitions(orbit) for orbit in occupied if orbit]
    profile = {}
    for partition in product(*choices):
        blocks = [schedules[block] for orbit in partition for block in orbit]
        if any(block is None for block in blocks):
            continue
        rotations = max(block[0] for block in blocks)
        events = tuple(event for _, schedule in blocks for event in schedule)
        rank = len(blocks)
        length = rotations + len(events)
        if rank not in profile or length < profile[rank][0]:
            profile[rank] = (length, events)
    return profile


def check_witness(initial, n, length, events, rank):
    mask = initial
    rotations = 0
    for time, step, position in sorted(events, key=lambda event: event[0]):
        for _ in range(time - rotations):
            mask = rotate(mask, n)
        rotations = time
        assert mask & (1 << position)
        mask = merge(mask, n, step, position)
    assert rotations + len(events) == length
    assert mask.bit_count() == rank


def check_all_ranks():
    automata = rank_checks = witnesses = 0
    for n in range(2, 8):
        subsets = [tuple(p for p in range(n) if bits & (1 << p)) for bits in range(1 << n)]
        if n <= 5:
            alphabets = [(forward, backward)
                         for forward, backward in product(subsets, repeat=2)
                         if forward or backward]
        else:
            alphabets = list(product(((p,) for p in range(n)), repeat=2))
        for step in range(1, n):
            g = gcd(n, step)
            orbits = [tuple((s + j * step) % n for j in range(n // g)) for s in range(g)]
            for forward, backward in alphabets:
                automata += 1
                images = transition_table(n, step, forward, backward)
                schedules = block_schedules(n, step, orbits, forward, backward)
                for initial in range(1, 1 << n):
                    profile = predicted_profile(initial, orbits, schedules)
                    actual = rank_distances(initial, images)
                    predicted = {rank: answer[0] for rank, answer in profile.items()}
                    assert predicted == actual, (n, step, forward, backward, initial,
                                                 predicted, actual)
                    rank_checks += initial.bit_count()
                    for rank, (length, events) in profile.items():
                        check_witness(initial, n, length, events, rank)
                        witnesses += 1
    print(f"Rank distances: {rank_checks:,} across {automata:,} automata")
    print(f"Optimal words applied: {witnesses:,}")


def check_extremal_minimum_rank():
    count = reset_count = 0
    for n in range(2, 14):
        full = (1 << n) - 1
        for d in range(1, n // 2 + 1):
            g = gcd(n, d)
            maximum = n - 1 + d // g * (n - d - g)
            for q in range(n):
                images = transition_table(n, d, (0,), (q,))
                distances = rank_distances(full, images)
                assert min(distances) == g
                actual = distances[g]
                assert actual <= maximum, (n, d, q, actual, maximum)
                if q == 0:
                    assert actual == maximum, (n, d, actual, maximum)
                if g == 1 and n >= 3:
                    e = n - d
                    delta = (q + d) % n
                    left, right = (d - 1) * e, (e - 2) * d
                    rotations = min(d * (e - 1), max(left, right + delta),
                                    max(left + (-delta) % n, right))
                    assert actual == n - 1 + rotations, (n, d, q, actual, rotations)
                    assert (actual == maximum) == (d <= delta <= 2 * d)
                    reset_count += 1
                count += 1
    print(f"Extremal minimum-rank criterion: {count:,} exact distances")
    print(f"Closed-form coprime reset criterion: {reset_count:,} exact distances")


if __name__ == "__main__":
    check_all_ranks()
    check_extremal_minimum_rank()
