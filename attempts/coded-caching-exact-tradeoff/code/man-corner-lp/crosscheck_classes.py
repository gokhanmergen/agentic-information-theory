"""Cross-check: the entropy-class partition computed by caching_lp.py (numpy
union-find over all subsets) equals the one computed independently by
check_certificate.py (closure + canonical partial-orbit labels).

Usage: python3 crosscheck_classes.py
"""
import itertools

from caching_lp import CachingLP
from check_certificate import build_equivalence

CASES = [(3, 3, ["123"]), (4, 4, ["1123"]), (4, 4, ["1234", "1123"]), (6, 5, ["11234"]),
         (5, 5, ["11234", "25113", "12341"])]
for N, K, Ds in CASES:
    D = [tuple(int(c) - 1 for c in s) for s in Ds]
    L = CachingLP(N, K, D)
    _, _, _, V, _, find = build_equivalence(N, K, D)
    assert V == L.names
    pair = {}
    for mask in range(1 << L.n):
        S = frozenset(V[i] for i in range(L.n) if (mask >> i) & 1)
        a, b = int(L.cid[mask]), find(S)
        pair.setdefault(("a", a), set()).add(b)
        pair.setdefault(("b", b), set()).add(a)
    ok = all(len(v) == 1 for v in pair.values())
    print(f"(N,K)=({N},{K}) D={Ds}: {L.m + 1} classes, partitions identical: {ok}")
    assert ok
