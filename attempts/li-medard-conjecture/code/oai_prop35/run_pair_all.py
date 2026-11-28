"""Run the pair certificate for all 3 regions x 7 rows of Table 1, and the concavity check
for the three kernels.  Prints one line per run and a final PASS.  About 1 minute on an
Apple M4 (single thread)."""
import json
import sys
import time

from ivlib import selftest
from pair_certificate import concavity_check, run

if __name__ == "__main__":
    selftest()
    t0 = time.time()
    out = []
    for rowi in (0, 2, 3):  # rows 0-1, 2, 3-6 share (L, U, V)
        r = concavity_check(rowi)
        print("concavity", r, flush=True)
        assert r["ok"]
    for case in (1, 2, 3):
        for rowi in range(7):
            r = run(case, rowi, maxdepth=40, verbose=False)
            out.append(r)
            print(json.dumps({k: r[k] for k in ("case", "row", "ok", "certified_leaves", "excluded_leaves",
                                                 "max_depth", "seconds") if k in r}), flush=True)
            if not r["ok"]:
                print("FAIL", r)
                sys.exit(1)
    tot = sum(r["certified_leaves"] for r in out)
    print(f"all 21 pair regions certified; {tot} certified leaf boxes; {time.time() - t0:.0f} s")
    print("PASS")
