"""Greedy search over demand subsets D for the symmetry-reduced Shannon LP.

Given a base demand list, evaluates the LP bound at cache size M for every
extension D + [e], with e ranging over one representative per orbit of
(base + [e]) under S_N x S_K.  Uses 2 worker processes.

Usage: python3 search_demands.py N K M "base1;base2" [topk] [sample]
   sample > 0: evaluate only a seeded random subsample (seed 0) of that many
   candidates among demands whose largest file multiplicities are (2,1,..) or (2,2,..)
   (demands 1-based strings, base may be "" for empty)
"""
import itertools
import sys
import time
from multiprocessing import Pool

import numpy as np

from caching_lp import CachingLP


def orbit_reps(N, K, base):
    nd = N ** K
    digits = np.array(list(itertools.product(range(N), repeat=K)))[:, ::-1]  # digit j = d_j
    pw = N ** np.arange(K)
    code = lambda d: int(sum(x * N ** j for j, x in enumerate(d)))
    tables = []
    for pi in itertools.permutations(range(N)):
        pi = np.array(pi)
        for sg in itertools.permutations(range(K)):
            inv = np.argsort(sg)
            e = pi[digits][:, inv]
            tables.append(e @ pw)
    T = np.array(tables, dtype=np.int32)  # |G| x nd
    bc = [code(d) for d in base]
    seen = {}
    for c in range(nd):
        if c in bc:
            continue
        S = T[:, bc + [c]]
        S = np.sort(S, axis=1)
        # lexicographic min row
        key = min(map(tuple, S))
        if key not in seen:
            seen[key] = c
    reps = []
    for c in seen.values():
        reps.append(tuple(int(x) for x in digits[c]))
    return reps


def evaluate(args):
    N, K, M, D = args
    t = time.time()
    L = CachingLP(N, K, D)
    r, _ = L.solve(M)
    return r, D, time.time() - t


if __name__ == "__main__":
    N, K = int(sys.argv[1]), int(sys.argv[2])
    M = float(eval(sys.argv[3]))
    base = [tuple(int(c) - 1 for c in s) for s in sys.argv[4].split(";") if s]
    topk = int(sys.argv[5]) if len(sys.argv) > 5 else 10
    reps = orbit_reps(N, K, base)
    sample = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    if sample and sample < len(reps):
        # deterministic subsample, restricted to demands with exactly one repeated file
        import random
        from collections import Counter
        pool = [e for e in reps if sorted(Counter(e).values(), reverse=True)[:2] in ([2, 1], [2, 2])]
        random.Random(0).shuffle(pool)
        reps = pool[:sample]
    print(f"{len(reps)} candidate extensions", flush=True)
    jobs = [(N, K, M, base + [e]) for e in reps]
    out = []
    with Pool(2) as p:
        for r, D, dt in p.imap_unordered(evaluate, jobs):
            out.append((r, D))
            print(f"{r:.6f}  {['' .join(str(x+1) for x in d) for d in D]}  ({dt:.1f}s)", flush=True)
    out.sort(key=lambda x: -x[0])
    print("TOP:")
    for r, D in out[:topk]:
        print(f"{r:.6f}  {';'.join(''.join(str(x+1) for x in d) for d in D)}")
