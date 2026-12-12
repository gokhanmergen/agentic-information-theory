"""Exact cross-checks for 2026-12-11-codex-scheduled.md. Python 3.10+."""
from collections import deque
from itertools import product


def columns(m, ell):
    xs = [0] + [1 << i for i in range(m)]
    ys = [0] + [1 << (m + j) for j in range(ell)]
    return [x | y for x, y in product(xs, ys) if x or y]


def distance_table(size, generators, starts):
    distances = [-1] * size
    queue = deque(starts)
    for x in queue:
        distances[x] = 0
    while queue:
        x = queue.popleft()
        for bit in generators:
            y = x ^ bit
            if distances[y] < 0:
                distances[y] = distances[x] + 1
                queue.append(y)
    assert min(distances) >= 0
    return distances


def direct(t):
    # Enumerate the entire ambient cube for the length-12 and -13 codes.
    checks = columns(5, 1)
    n = len(checks) + t
    halves = [[], []]
    for x in range(1 << len(checks)):
        syndrome = 0
        for j, col in enumerate(checks):
            if x >> j & 1:
                syndrome ^= col
        if syndrome in (0, 31):
            bit = int(syndrome == 31)
            halves[bit].append((x << t) | (bit * ((1 << t) - 1)))
    assert list(map(len, halves)) == [32, 32]
    words = halves[0] + halves[1]
    assert all(any(w >> j & 1 for w in words) for j in range(n))
    bits = [1 << i for i in range(n)]
    radius = max(distance_table(1 << n, bits, words))
    norms = []
    for j in range(n):
        d0, d1 = (distance_table(1 << n, bits, [w for w in words if (w >> j & 1) == b])
                  for b in range(2))
        norms.append(max(a + b for a, b in zip(d0, d1)))
    print(f"length {n}, radius {radius}, norms {norms}")
    assert radius == 3 and norms[:t] == [6 + t] * t
    assert max(norms[t:]) <= 7


def check_family():
    cases = 0
    for r in range(2, 8):
        for t in range(1, r):
            for w in (2 * r, 2 * r + 1):
                m, ell = w - t, r - t
                checks = columns(m, ell)
                d = distance_table(1 << (m + ell), checks, [0])
                v = (1 << m) - 1
                assert d[v] + t == w
                radius = norm = 0
                for s, a in enumerate(d):
                    b = d[s ^ v]
                    norm = max(norm, a + b + t)
                    for j in range(t + 1):
                        radius = max(radius, min(a + j, b + t - j))
                assert radius == r and norm == w + ell
                cases += 1
    print(f"{cases} syndrome checks passed")


if __name__ == "__main__":
    direct(1)
    direct(2)
    check_family()
