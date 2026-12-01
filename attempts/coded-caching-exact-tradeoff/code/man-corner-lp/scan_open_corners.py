"""Shannon-LP bounds (single demand, symmetry-reduced) at open MAN corners.

Usage: python3 scan_open_corners.py [N,K,t ...]   single-demand runs
       python3 scan_open_corners.py --multi        Brembilla et al. (arXiv:2511.19639)
                                                   demand sets T5.3, T6.2-T6.4, Shannon only
                                                   (about 1-2 min each)
"""
import sys
import time
from fractions import Fraction as F

from caching_lp import CachingLP

RUNS = [
    # (N, K, t, demands)
    (6, 5, 1, ["11234", "12345", "11223", "11123"]),
    (7, 5, 1, ["11234", "12345", "11223"]),
    (8, 5, 1, ["11234", "12345"]),
    (9, 5, 1, ["11234", "12345"]),
    (6, 6, 1, ["112345", "112234"]),
    (6, 6, 2, ["112345", "112234"]),
    (8, 6, 2, ["112345", "123456"]),
    (7, 6, 1, ["112345", "123456"]),
    (8, 6, 1, ["112345", "123456"]),
    (9, 6, 1, ["112345", "123456"]),
]
MULTI = [
    (5, 5, [1], "11234;25114;12341"),            # T5.3
    (6, 6, [1, 2], "112345;121356;156312"),      # T6.2
    (6, 6, [1, 2], "112345;123464;116423"),      # T6.3
    (6, 6, [1, 2, 3], "112345;112456;115634"),   # T6.4
]
if __name__ == "__main__" and sys.argv[1:] == ["--multi"]:
    for N, K, ts, Ds in MULTI:
        D = [tuple(int(c) - 1 for c in x) for x in Ds.split(";")]
        t0 = time.time()
        L = CachingLP(N, K, D)
        for t in ts:
            M = F(t * N, K)
            r, _ = L.solve(float(M))
            print(f"(N,K,t)=({N},{K},{t}) M={M} MAN={F(K-t,t+1)}  D={Ds}: LP={r:.6f}", flush=True)
        print(f"   [{time.time()-t0:.0f}s]", flush=True)
    sys.exit(0)
if __name__ == "__main__":
    sel = sys.argv[1:]
    for N, K, t, Ds in RUNS:
        if sel and f"{N},{K},{t}" not in sel:
            continue
        M = F(t * N, K)
        for s in Ds:
            D = [tuple(int(c) - 1 for c in s)]
            t0 = time.time()
            L = CachingLP(N, K, D)
            r, _ = L.solve(float(M))
            print(f"(N,K,t)=({N},{K},{t}) M={M} MAN={F(K-t,t+1)}  D={s}: LP={r:.6f}  "
                  f"[classes {L.m}, rows {len(L.ineq_ids)}, {time.time()-t0:.0f}s]", flush=True)
