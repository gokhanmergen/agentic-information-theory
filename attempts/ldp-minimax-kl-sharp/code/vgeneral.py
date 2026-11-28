"""Boundary minimax value V(Sigma) for a general (not necessarily exchangeable) covariance.

Same algorithm as wfunc.py but with sparselocal.SparseLocal(sym=False): the prior has no
symmetry constraint, the initial prior is the product of 1-D least-favourable priors scaled by
sqrt(Sigma_aa), and candidate atoms range over the full grid {0, .5, ..., 6.5}^d * max sd.
"""
import itertools, time
import numpy as np
from sparselocal import SparseLocal


def solve_general(Sigma, G=16, rounds=30, outer=6, cstep=0.5, verbose=False):
    Sigma = np.asarray(Sigma, float)
    d = Sigma.shape[0]
    sd = np.sqrt(np.diag(Sigma))
    lev = np.array([0.0, 1.66, 3.58, 5.8]); lw = np.array([0.578, 0.375, 0.045, 0.0015])
    reps, W = [], []
    for c in itertools.product(range(4), repeat=d):
        reps.append([lev[i] * sd[a] for a, i in enumerate(c)])
        W.append(np.prod(lw[list(c)]))
    sl = SparseLocal(Sigma, gh=G, sym=False)
    sl.set_prior(reps, W)
    levels = np.arange(0, 6.5001, cstep) * sd.max()
    t = time.time()
    for o in range(outer):
        B, R = sl.optimise(rounds=rounds)
        cands, Rc = sl.candidate_max(levels)
        if verbose:
            print('   outer=%d B=%.7f Rmax=%.7f natoms=%d t=%.0fs' % (o, B, Rc.max(), len(sl.reps),
                                                                    time.time() - t), flush=True)
        if o < outer - 1:
            sl.add_candidates(cands, Rc, B, nadd=10)
    return B, float(Rc.max()), sl
