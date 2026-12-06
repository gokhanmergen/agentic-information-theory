"""Targeted long-limit checks of hard two-point requests (points (0,0) and (1,s) with s a non-stored slope)."""
import sys, time
from line_array_sat import build, batch_ok
cases = [  # (p, c, multiplicities, B)
    (11, 3, (3, 2), (1, 10)),
    (11, 3, (2, 3), (1, 10)),
    (11, 5, (3, 3), (1, 10)),
    (11, 6, (3, 3), (1, 10)),
    (13, 4, (3, 3), (1, 12)),
]
which = [int(a) for a in sys.argv[1:]] or range(len(cases))
for i in which:
    p, c, (ma, mb), B = cases[i]
    pts, idx, cols = build(p, c, True)
    t = time.time(); r = batch_ok(p, cols, [idx[(0, 0)]] * ma + [idx[B]] * mb, 3000)
    print(f"p={p} c={c} k={ma+mb}: {ma}x(0,0)+{mb}x{B}: {r}  ({time.time()-t:.0f}s)", flush=True)
