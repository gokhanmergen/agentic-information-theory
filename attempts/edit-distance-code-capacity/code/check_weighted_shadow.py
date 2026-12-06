"""Exact check of the two load-bearing facts in 2026-12-04-codex-scheduled.md (deletion list-decoding
converse): for the forward 'Markov target' process with deletion parameter u in (0, 1-1/q],
 (a) the emitted block X of length l is exactly uniform on [q]^l;
 (b) W_u(y|x) <= q^l p^m (u/(q-1))^(l-m) Q_{u,m}(y)  for all x, y (inequality (2)),
where p = 1-u, a = 1/(q p) is the target stay probability, Q_{u,m} is the law of the first m targets.
Exact rational arithmetic, all l <= 6 (q=2) and l <= 4 (q=3), several u."""
from fractions import Fraction as F
from collections import defaultdict
import itertools
def run(q, l, u):
    p = 1 - u; a = F(1, q) / p
    stay = lambda s, t: a if s == t else (1 - a) / (q - 1)
    joint = defaultdict(F)          # (x, y) -> prob
    # state: (x so far, y so far, current target)
    states = {((), (), s): F(1, q) for s in range(q)}
    for _ in range(l):
        new = defaultdict(F)
        for (x, y, s), pr in states.items():
            for t in range(q):                         # keep: emit target s, advance to t
                new[(x + (s,), y + (s,), t)] += pr * p * stay(s, t)
            for e in range(q):                         # delete: emit e != s, target stays
                if e != s: new[(x + (e,), y, s)] += pr * u / (q - 1)
        states = new
    for (x, y, s), pr in states.items(): joint[(x, y)] += pr
    # Q_{u,m}
    def Q(y):
        if not y: return F(1)
        pr = F(1, q)
        for i in range(1, len(y)): pr *= stay(y[i-1], y[i])
        return pr
    marg = defaultdict(F)
    for (x, y), pr in joint.items(): marg[x] += pr
    uniform = all(marg[x] == F(1, q ** l) for x in itertools.product(range(q), repeat=l))
    ok2 = True; tight = 0
    for (x, y), pr in joint.items():
        if pr == 0: continue
        W = pr / marg[x]; m = len(y)
        bound = F(q) ** l * p ** m * (u / (q - 1)) ** (l - m) * Q(y)
        if W > bound: ok2 = False
        tight = max(tight, float(W / bound))
    return uniform, ok2, tight
for q, L, us in [(2, 6, [F(1,10), F(1,4), F(1,3), F(1,2)]), (3, 4, [F(1,10), F(1,3), F(1,2), F(2,3)])]:
    for l in range(1, L + 1):
        for u in us:
            uni, ok, tight = run(q, l, u)
            print(f"q={q} l={l} u={u}: X uniform={uni}  (2) holds={ok}  max W/bound={tight:.4f}")
