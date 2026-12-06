"""Exhaustive check of Claim 1 of 2026-12-03-codex-attack-cerny.md (Cerny bound for automata whose letters are one
permutation and any number of simple idempotents e_{p->q}: p |-> q, all other states fixed).
For n <= N, every cycle type of the permutation (conjugacy suffices: relabelling states), and every choice of
1 or 2 simple idempotents; reset threshold by BFS over subsets (shortest word mapping the full set to a singleton).
Reports the maximum reset threshold found vs (n-1)^2, and the extremal count."""
import itertools, sys
from collections import deque
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield []; return
    for k in range(min(n, m), 0, -1):
        for rest in partitions(n - k, k): yield [k] + rest
def perm_of(ct):
    p, s = [], 0
    for k in ct:
        p += [s + (i + 1) % k for i in range(k)]; s += k
    return p
def rt(n, letters):
    full = (1 << n) - 1
    tabs = []
    for f in letters:
        # image of subset via byte tables
        bt = []
        for byte in range((n + 7) // 8):
            t = []
            for v in range(256):
                img = 0
                for b in range(8):
                    if v >> b & 1 and byte*8 + b < n: img |= 1 << f[byte*8 + b]
                t.append(img)
            bt.append(t)
        tabs.append(bt)
    def img(bt, S):
        r, i = 0, 0
        while S:
            r |= bt[i][S & 255]; S >>= 8; i += 1
        return r
    dist = {full: 0}; dq = deque([full])
    while dq:
        S = dq.popleft()
        if S & (S - 1) == 0: return dist[S]
        for bt in tabs:
            T = img(bt, S)
            if T not in dist: dist[T] = dist[S] + 1; dq.append(T)
    return None   # not synchronizing
N = int(sys.argv[1])
for n in range(2, N + 1):
    idems = [[q if i == p else i for i in range(n)] for p in range(n) for q in range(n) if p != q]
    for k in (1, 2):
        best, cnt, total, sync = -1, 0, 0, 0
        for ct in partitions(n):
            perm = perm_of(ct)
            for E in itertools.combinations(idems, k):
                total += 1
                r = rt(n, [perm] + list(E))
                if r is None: continue
                sync += 1
                if r > best: best, cnt = r, 1
                elif r == best: cnt += 1
        print(f"n={n} idempotents={k}: {total} automata ({sync} synchronizing); max reset threshold {best} "
              f"(Cerny bound {(n-1)**2}) {'OK' if best <= (n-1)**2 else 'VIOLATION'}; attained {cnt} times", flush=True)
