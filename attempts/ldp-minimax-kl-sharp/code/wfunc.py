"""Compute W_d(rho) (exchangeable boundary minimax value, unit diagonal) for a list of rho.

usage: python3 wfunc.py d G rho1,rho2,... out.json [rounds] [outer] [cand_step] [init.json]

For each rho: start from a product of the 1-D least-favourable prior (or a warm start from
init.json / the previous rho), run symlocal.SymLocal.optimise with (symmetry-reduced) tensor
Gauss-Hermite quadrature (G nodes per axis), add candidate orbits from a grid of sorted vectors
with spacing cand_step on [0, BOX] (env WF_BOX, default 6.5), and report
   B     = Bayes risk of the final prior   (a lower bound on W_d(rho), up to quadrature error),
   Rmax  = max risk of its Bayes rule over the candidate points in [0, INNER]^d (env WF_INNER,
           default 5)  (KKT/convergence
           diagnostic: equals B at an exact least-favourable prior; it is NOT a certified upper
           bound on W_d, because points outside the box and between grid points are not covered).
Quadrature error is ~1e-5 relative per axis for G >= 14 (checked in 1-D against exact sums).
"""
import sys, json, time, itertools
import numpy as np
from sparselocal import SparseLocal, orbit
from symlocal import SymLocal

import os
INNER = float(os.environ.get("WF_INNER", 5.0))  # diagnostic: max risk over candidates in [0, INNER]^d
BOX = float(os.environ.get("WF_BOX", 6.5))      # candidate atoms are added from [0, BOX]^d
V1 = 0.378974886   # W_1 lower bound from v1_mpmath.py (only used to print W/(d V1))


def product_init(d):
    lev = [0.0, 1.66, 3.58, 5.8]
    lw = [0.578, 0.375, 0.045, 0.0015]
    reps, W = [], []
    thr = float(os.environ.get("WF_PRUNE_INIT", 0.0))   # drop initial orbits lighter than thr
    for c in itertools.combinations_with_replacement(range(4), d):
        r = [lev[i] for i in c]
        w = np.prod([lw[i] for i in c]) * len(orbit(r))
        if w >= thr:
            reps.append(r); W.append(w)
    return reps, W


def merge(reps, W, tol=1e-6):
    out_r, out_w = [], []
    for r, w in zip(reps, W):
        for i, q in enumerate(out_r):
            if np.max(np.abs(np.array(q) - np.array(r))) < tol:
                out_w[i] += w
                break
        else:
            out_r.append(list(r)); out_w.append(w)
    return out_r, out_w


def solve_rho(d, rho, G, init, rounds=40, outer=4, cand_step=0.5, verbose=True):
    S = (1 - rho) * np.eye(d) + rho * np.ones((d, d))
    sl = SymLocal(S, G=G)   # symmetry-reduced tensor Gauss-Hermite (exact re-summation)
    reps, W = merge(*init)
    sl.set_prior(reps, W)
    t = time.time()
    levels = np.arange(0, BOX + 1e-9, cand_step)
    for o in range(outer):
        B, R = sl.optimise(rounds=rounds)
        cands, Rc = sl.candidate_max(levels)
        inner = cands.max(axis=1) <= INNER + 1e-9
        Rin = Rc[inner].max()
        if verbose:
            print('  d=%d rho=%.4f outer=%d B=%.7f Rmax[0,%g]=%.7f Rmax[0,box]=%.7f (at %s) norb=%d t=%.0fs' % (
                d, rho, o, B, INNER, Rin, Rc.max(), cands[np.argmax(Rc)], len(sl.reps),
                time.time() - t), flush=True)
        if o < outer - 1:
            sl.add_candidates(cands, Rc, B, nadd=10)
    reps, W = merge(sl.reps.tolist(), list(sl.W))
    return dict(d=d, rho=rho, G=G, B=B, Rmax=float(Rin), Rmax_box8=float(Rc.max()), reps=reps,
                W=list(map(float, W)), time=time.time() - t)


if __name__ == '__main__':
    d = int(sys.argv[1]); G = int(sys.argv[2])
    rhos = [float(x) for x in sys.argv[3].split(',')]
    out = sys.argv[4]
    rounds = int(sys.argv[5]) if len(sys.argv) > 5 else 40
    outer = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    cstep = float(sys.argv[7]) if len(sys.argv) > 7 else 0.5
    if len(sys.argv) > 8:
        r0 = json.load(open(sys.argv[8]))
        r0 = r0[-1] if isinstance(r0, list) else r0
        init = (r0['reps'], r0['W'])
    else:
        init = product_init(d)
    res = []
    for rho in rhos:
        r = solve_rho(d, rho, G, init, rounds, outer, cstep)
        print('RESULT d=%d rho=%.4f B=%.7f Rmax=%.7f W/(d V1)=%.6f gap=%.2e' % (
            d, rho, r['B'], r['Rmax'], r['B'] / (d * V1), (r['Rmax'] - r['B']) / r['B']), flush=True)
        res.append(r)
        init = (r['reps'], r['W'])
        json.dump(res, open(out, 'w'))
