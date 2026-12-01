"""Exhaustive check: PG(4,2) (points = nonzero vectors of F2^5) has no 10 pairwise disjoint lines.
10 disjoint lines cover 30 of the 31 points, so at most one point is a hole. DFS over the lowest
uncovered point: it is either the single allowed hole or covered by one of the 15 lines through it."""
LINES = {frozenset((h, k, h ^ k)) for h in range(1, 32) for k in range(1, 32) if h != k}
assert len(LINES) == 155
lines_through = {p: [l for l in LINES if p in l] for p in range(1, 32)}
assert all(len(v) == 15 for v in lines_through.values())
found = []
def dfs(covered, holes, nlines):
    if nlines == 10:
        found.append(1); return True
    free = [p for p in range(1, 32) if p not in covered]
    if not free:
        return False
    p = free[0]
    for l in lines_through[p]:
        if not (l & covered) and dfs(covered | l, holes, nlines + 1):
            return True
    if holes < 1 and dfs(covered | {p}, holes + 1, nlines):
        return True
    return False
print('10 pairwise disjoint lines in PG(4,2) exist:', dfs(frozenset(), 0, 0))
