"""Compare the 4-level superposition support h_sup(lam) with the 'merged 3-receiver'
outer bound O(W) (Claim 4 of the attempt file), for binary-input channels.

O(W) = { R >= 0 : (R1+R2, R3, R4) in Sup3(Y1,Y3,Y4),
                  (R1, R2+R3, R4) in Sup3(Y1,Y2,Y4),
                  (R1, R2, R3+R4) in Sup3(Y1,Y2,Y3) }.
Each Sup3 is replaced by a polyhedral outer approximation from its support values in
all directions of a simplex grid (step 1/G), and max lam.R over the polytope is an LP.
NUMERICAL ONLY: support values are grid (achievable) values, hence very slightly
below the true values; the outer polytope is therefore very slightly too small.

usage: python merged_outer.py
"""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from ln4_core import sup_support, bsc, bec, less_noisy_defect, degraded_lp


def simplex_dirs(G):
    out = []
    for a in range(G + 1):
        for b in range(G + 1 - a):
            out.append(np.array([a, b, G - a - b], float) / G)
    return out


def merged_polytope(Ws, G=24, N=4001):
    rows, rhs = [], []
    merges = {  # triple of receivers, map R(4) -> merged R(3)
        (0, 2, 3): np.array([[1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], float),
        (0, 1, 3): np.array([[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], float),
        (0, 1, 2): np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1]], float),
    }
    for trip, M in merges.items():
        Wt = [Ws[i] for i in trip]
        for mu in simplex_dirs(G):
            h = sup_support(Wt, mu, N=N)
            rows.append(mu @ M)
            rhs.append(h)
    return np.array(rows), np.array(rhs)


def lp_max(lam, A, b):
    res = linprog(-np.asarray(lam, float), A_ub=A, b_ub=b, bounds=[(0, None)] * 4,
                  method="highs")
    return -res.fun, res.x


def check_chain(Ws):
    return [less_noisy_defect(Ws[i], Ws[i + 1]) for i in range(3)]


def run(name, Ws, lams, G=24, N=4001):
    print(f"== {name}")
    print("  less-noisy defects (<=~0 ok):", ["%.1e" % d for d in check_chain(Ws)])
    print("  degraded residuals 1>2,2>3,3>4:",
          ["%.3f" % degraded_lp(Ws[i], Ws[i + 1]) for i in range(3)])
    A, b = merged_polytope(Ws, G=G, N=N)
    worst = 0
    for lam in lams:
        hs = sup_support(Ws, lam, N=N)
        ho, x = lp_max(lam, A, b)
        worst = max(worst, ho - hs)
        print("  lam=%s  h_sup=%.5f  h_O=%.5f  gap=%.5f  argmax=%s" %
              (np.round(lam, 3), hs, ho, ho - hs, np.round(x, 4)))
    print("  worst gap", worst)


if __name__ == "__main__":
    lams = [np.array(l, float) for l in
            [(1, 2, 3, 4), (1, 1.5, 2, 4), (1, 3, 3.5, 4), (1, 1.2, 1.4, 1.6),
             (0.5, 1, 3, 4), (1, 2, 2.2, 6), (0.2, 1, 1.1, 1.3), (1, 1.1, 3, 3.3)]]
    # Family A (Remark 2 of Wang-Nair, perturbed): BEC, BEC, BSC, BSC
    run("degraded sanity: BSC .02,.05,.1,.2", [bsc(.02), bsc(.05), bsc(.1), bsc(.2)], lams)
    run("A: BEC .25, BEC .3, BSC .1, BSC .12",
        [bec(.25), bec(.3), bsc(.1), bsc(.12)], lams)
    run("A': BEC .3, BEC .34, BSC .1, BSC .105",
        [bec(.3), bec(.34), bsc(.1), bsc(.105)], lams)
