"""Exhaustive check of the k-batch property of the AG(2,p) line-parity array (c directions + global parity)
over all requests with at most `maxdist` distinct points, modulo translations and dilations (both preserve
every parallel class).  Usage: python exhaustive.py p c k maxdist"""
import sys, itertools
from line_array_sat import build, batch_ok

def partitions(k, m):
    # multiplicity vectors of length m summing to k, all >= 1, nonincreasing order irrelevant (we try all orderings)
    for comp in itertools.product(range(1, k + 1), repeat=m):
        if sum(comp) == k: yield comp

if __name__ == "__main__":
    p, c, k, maxdist = map(int, sys.argv[1:5])
    pts, idx, cols = build(p, c, True)
    seen = set(); tested = fails = unknown = 0
    others = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    for m in range(1, maxdist + 1):
        for rest in itertools.combinations(others, m - 1):
            Ps = [(0, 0)] + list(rest)
            for mult in partitions(k, m):
                # canonical form under translation + dilation
                ms = list(zip(Ps, mult)); keys = []
                for (P0, _) in ms:
                    for lam in range(1, p):
                        keys.append(tuple(sorted((((Q[0]-P0[0])*lam) % p, ((Q[1]-P0[1])*lam) % p, mu) for Q, mu in ms)))
                key = min(keys)
                if key in seen: continue
                seen.add(key); tested += 1
                req = []
                for Q, mu in ms: req += [idx[Q]] * mu
                r = batch_ok(p, cols, req, 300)
                if r is None: unknown += 1; print("  UNKNOWN", ms, flush=True)
                elif not r:
                    fails += 1
                    if fails <= 5: print("  FAIL", ms, flush=True)
        print(f"p={p} c={c} k={k}: up to {m} distinct points: {tested} orbit requests, {fails} fail, {unknown} unknown", flush=True)
