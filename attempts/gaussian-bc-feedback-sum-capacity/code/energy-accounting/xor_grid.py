"""Exhaustive grid companion to xor_toy.py (same scheme family XOR(a, c, tk, tn); see that file).
Nelder-Mead in xor_toy.py is a local search; this script scans a fixed grid instead, so the
reported maxima do not depend on starting points.  Floating-point quadrature (h = 0.1, the
maximisers re-evaluated at h = 0.05).  NUMERICAL EVIDENCE ONLY.

For each a it reports
  * max over the grid of the total V/E,
  * max over the grid of the incremental efficiency eta = (V - V0)/(E - E0) of the XOR slot.
Note eta may exceed 1/2 in principle (one XOR symbol can inform both receivers, so eta <= 1 is
the only a-priori bound); the scheme beats V/E = 1/2 only if eta > 1/2 AND that outweighs
V0/E0 < 1/2.
Run: python xor_grid.py      (about 10 minutes)
"""
import itertools
import numpy as np
from scipy.stats import norm
from xor_toy import mi_rx1, INF

A_GRID = [0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
C_GRID = [0.05, 0.5, 1.0, 2.0, 3.0, 5.0]
TK_GRID = [-INF, -1.0, 0.0, 0.5, 1.0, 2.0]
TN_GRID = [-0.5, 0.0, 0.5, 1.0, 2.0, INF]


def main():
    gmax_r, gmax_e = 0.0, 0.0
    for a in A_GRID:
        V0 = {h: 2 * mi_rx1(a, 0.0, 0.0, INF, h) for h in (0.1, 0.05)}
        E0 = 2 * a * a
        best_r, best_e = (V0[0.1] / E0, (0.0, None, None)), (-1.0, None)
        for c, tk, tn in itertools.product(C_GRID, TK_GRID, TN_GRID):
            dE = c * c * (norm.cdf(tn - a) * norm.sf(tk - a)) ** 2
            if dE < 1e-6 * E0:
                continue
            V = 2 * mi_rx1(a, c, tk, tn, 0.1)
            r = V / (E0 + dE)
            e = (V - V0[0.1]) / dE
            if r > best_r[0]:
                best_r = (r, (c, tk, tn))
            if e > best_e[0]:
                best_e = (e, (c, tk, tn))
        # re-evaluate maximisers at h = 0.05
        c, tk, tn = best_e[1]
        dE = c * c * (norm.cdf(tn - a) * norm.sf(tk - a)) ** 2
        e05 = (2 * mi_rx1(a, c, tk, tn, 0.05) - V0[0.05]) / dE
        if best_r[1][1] is None:
            r05, rs = V0[0.05] / E0, "c=0 (no XOR)"
        else:
            c2, tk2, tn2 = best_r[1]
            dE2 = c2 * c2 * (norm.cdf(tn2 - a) * norm.sf(tk2 - a)) ** 2
            r05 = 2 * mi_rx1(a, c2, tk2, tn2, 0.05) / (E0 + dE2)
            rs = f"(c,tk,tn)={best_r[1]}"
        gmax_r, gmax_e = max(gmax_r, r05), max(gmax_e, e05)
        print(f"a={a:4}: V0/E0={V0[0.05]/E0:.6f} | max V/E={r05:.6f} at {rs} | "
              f"max eta={e05:.5f} at (c,tk,tn)={best_e[1]}", flush=True)
    print(f"\nGrid maxima: V/E = {gmax_r:.6f} (< 1/2: {gmax_r < 0.5}),  eta = {gmax_e:.5f}")


if __name__ == "__main__":
    main()
