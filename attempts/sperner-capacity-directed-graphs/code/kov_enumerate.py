"""Enumerate all digraphs (no loops; 2-cycles allowed) on n <= 5 vertices up to isomorphism.

Usage: python3 kov_enumerate.py OUT.txt      (needs numpy; ~10 s)

A digraph on [n] is a bitmask over the n(n-1) ordered pairs (u, v), u != v, in the order
PAIRS[n]. The canonical representative of a class is the minimum mask over all n!
relabellings. Writes one line "n mask" per class. Expected class counts (OEIS A000273):
1, 3, 16, 218, 9608 (total 9846, the number quoted by Kiviluoto-Ostergard-Vaskelainen).
"""
import itertools, sys
import numpy as np


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def canonical_classes(n):
    P = pairs(n)
    idx = {p: k for k, p in enumerate(P)}
    m = len(P)
    masks = np.arange(1 << m, dtype=np.uint32)
    best = masks.copy()
    for perm in itertools.permutations(range(n)):
        img = np.zeros_like(masks)
        for k, (u, v) in enumerate(P):
            bit = (masks >> np.uint32(k)) & np.uint32(1)
            img |= bit << np.uint32(idx[(perm[u], perm[v])])
        np.minimum(best, img, out=best)
    return sorted(set(best.tolist()))


if __name__ == "__main__":
    out = open(sys.argv[1], "w")
    total = 0
    for n in range(1, 6):
        cl = canonical_classes(n)
        print(f"n={n}: {len(cl)} classes", flush=True)
        total += len(cl)
        for c in cl:
            out.write(f"{n} {c}\n")
    print("total", total)
