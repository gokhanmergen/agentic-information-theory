#!/usr/bin/env python3
"""Positive control: HLL's ternary base channel has a two-letter DUAL gain at its dual point
c = (alpha, 1-alpha, 1, 1, 1, a)  (HLL arXiv:2608.19869v1 (14)-(17); constants as transcribed and
cross-checked in ../review/search_FT.py and ../independent-cert/model.py).

  target : evaluate G_{T(x)T}(P_{UVX^2 | Q=q, Wc=w}; c (+) c) on each component of HLL's Appendix-A
           two-letter law (../hll_check.py TABLE), versus 2*G(19).  G(19) is HLL's one-letter dual
           optimum, certified to within 1e-12 nats in ../independent-cert.
  search : run the SAME blind multistart search used on binary-input channels (gdual.py, random
           Dirichlet starts, no seeding from the witness) on T(x)T with |U| = |V| = 4, stochastic X,
           and report how many starts end above 2*G(19).  This calibrates detection power.

usage: python -I hll_control.py <starts> <iters> <seed>
"""
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'review'))
import gdual as g  # noqa: E402
from search_FT import TY, TZ, AL, AV, G19  # noqa: E402

_src = open(os.path.join(HERE, '..', 'hll_check.py'), encoding='utf-8').read()
_ns = {}
exec(_src[_src.index('TABLE = ['):_src.index('TYf =')], _ns)  # our own repository file
TABLE = _ns['TABLE']


def hll2():
    a2 = (AV[:, None] + AV[None, :]).ravel()
    return np.kron(TY, TY), np.kron(TZ, TZ), (AL, 1 - AL, 1.0, 1.0, 1.0, a2)


def main():
    starts, iters, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    TY2, TZ2, c2 = hll2()
    D = g.Dual(TY2, TZ2, c2)
    print(f"2*G19 = {2 * G19:.15f} nats")
    for q in (0, 1):
        for w in (0, 1):
            P = np.zeros((4, 4, 9))
            for (qq, ww, u, v, xs, num) in TABLE:
                if qq == q and ww == w:
                    P[u, v, 3 * int(xs[0]) + int(xs[1])] += num
            P /= P.sum()
            G = float(D.value(P))
            print(f"witness component q={q} wc={w}: G2 - 2G19 = {G - 2 * G19:+.4e} nats  "
                  f"I(X1;X2)={float(g.mi_x1x2(P, 3)):.4f}  I(U;V)={float(g.mi_uv(P)):.4f}")
    t = time.time()
    # exactly the per-trial detector of binary_search.py: shapes (4,4) x starts, (2,3),(3,2) x starts/2
    nrep = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    detected = 0
    for rep in range(nrep):
        rng = np.random.default_rng([seed, rep])
        best, hits, tot, Pbest = -np.inf, 0, 0, None
        for nu, nv, B in ((4, 4, starts), (2, 3, starts // 2), (3, 2, starts // 2)):
            P0 = g.random_starts(rng, B, nu, nv, 9)
            G, P = g.mirror_ascent(D, P0, iters)
            d = G - 2 * G19
            hits += int((d > 1e-7).sum())
            tot += B
            i = int(np.argmax(d))
            if d[i] > best:
                best, Pbest = float(d[i]), P[i]
        detected += best > 1e-7
        px = Pbest.sum((0, 1))
        print(f"rep {rep}: blind detector run ({starts}+{starts // 2}+{starts // 2} starts x {iters} iters): "
              f"best G2-2G19 = {best:+.4e} nats; starts ending with gain > 1e-7: {hits}/{tot}; at best: "
              f"I(X1;X2)={float(g.mi_x1x2(Pbest, 3)):.4f}, P(X1=X2)={px[[0, 4, 8]].sum():.4f}  "
              f"[{time.time() - t:.0f}s]", flush=True)
    print(f"DETECTION: {detected}/{nrep} independent detector runs find the HLL two-letter dual gain")


if __name__ == '__main__':
    main()
