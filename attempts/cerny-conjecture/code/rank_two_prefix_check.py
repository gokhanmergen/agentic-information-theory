"""Sanity checks for 2026-12-08-claude-opus-5-5-rank-two-lean.md.

1. Exact BFS on the subset automaton: shortest word to rank <= r and reset threshold rt.
2. Checks rt <= l2 + C(n,2) (l2 = shortest rank<=2 word) on seeded random automata.
3. Prints, for Cerny automata C_n, l2 and rt, showing l2 + C(n,2) > (n-1)^2 for n >= 4
   (the dead end recorded in the attempt).
Deterministic (seed 20261208). Runtime: a few seconds.
"""
import random
from collections import deque
from math import comb


def bfs_ranks(n, letters):
    """Return dict r -> shortest length of a word of rank <= r (from the full set)."""
    start = frozenset(range(n))
    dist = {start: 0}
    q = deque([start])
    best = {}
    while q:
        s = q.popleft()
        d = dist[s]
        for r in range(len(s), n + 1):
            best.setdefault(r, d)
        for a in letters:
            t = frozenset(a[x] for x in s)
            if t not in dist:
                dist[t] = d + 1
                q.append(t)
    return best


def cerny(n):
    return [tuple((x + 1) % n for x in range(n)), tuple(1 if x == 0 else x for x in range(n))]


def main():
    for n in range(3, 9):
        b = bfs_ranks(n, cerny(n))
        print(f"C_{n}: l2={b[2]} rt={b[1]} l2+C(n,2)={b[2] + comb(n, 2)} (n-1)^2={(n - 1) ** 2}")
    rng = random.Random(20261208)
    checked = 0
    for _ in range(4000):
        n = rng.randint(2, 7)
        k = rng.randint(1, 3)
        letters = [tuple(rng.randrange(n) for _ in range(n)) for _ in range(k)]
        b = bfs_ranks(n, letters)
        if 1 not in b:
            continue
        checked += 1
        assert b[1] <= b[2] + comb(n, 2), (n, letters)
        assert b[1] <= 2 ** n - n - 1, (n, letters)
        if any(len(set(a)) <= 2 for a in letters):
            assert b[1] <= (n - 1) ** 2
    print(f"random synchronizing automata checked: {checked}, all bounds hold")


if __name__ == "__main__":
    main()
