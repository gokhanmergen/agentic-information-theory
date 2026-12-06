"""Interval certificate: Q1(N_p (x) A_{1/2}^{(x)k}) > 0 for EVERY p in [p_1, p_m] (two-Pauli
or depolarizing N_p), from inputs optimised on a grid p_1 < ... < p_m.

For a fixed exact input R, sigma_B(p) is affine in p, and the environment state
E(p) = C(p) E_1 C(p) (C = diag of the p-dependent Kraus coefficients) has the same
nonzero spectrum as W C(p)^2 W^dag, which is affine in p.  Hence S_B(p) and S_E(p) are
CONCAVE in p.  On [p_i, p_{i+1}] with the input R_i optimised at p_i:
   S_B(p) >= chord of S_B between p_i and p_{i+1}                (concavity),
   S_E(p) <= S_E(p_i) + s (p - p_i),  s = (S_E(p_i) - S_E(p_i - h)) / h   (secant extension),
so I_c(R_i, p) >= a linear function of p, positive on the interval iff positive at both
ends.  All entropies are rigorous ball enclosures.
Usage: python interval_cert.py fam k GRIDDIR h_numer/h_denom"""
import sys, glob, re
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from certify_pair import rational_input, entropies
from flint import arb
Q = lambda x: arb(x.numerator) / x.denominator   # exact rational -> arb

fam, k, gdir, h = sys.argv[1], int(sys.argv[2]), sys.argv[3], F(sys.argv[4])
files = sorted(glob.glob(f"{gdir}/rho_{fam}_k{k}_p*.npy"))
grid = [(F(re.search(r"_p([0-9.]+)\.npy", f).group(1)), f) for f in files]
ok_upto = None
for (p, f), (pn, _) in zip(grid, grid[1:]):
    R = rational_input(np.load(f))
    sB1, sE1 = entropies(p, R, k, fam)
    sB2, _ = entropies(pn, R, k, fam)
    _, sE0 = entropies(p - h, R, k, fam)
    slope = (sE1 - sE0) / Q(h)
    lo1 = sB1 - sE1
    lo2 = sB2 - (sE1 + slope * Q(pn - p))
    good = bool(lo1 > 0 and lo2 > 0)
    print(f"[{p}, {pn}]: I_c lower bound at ends {lo1.str(5)} , {lo2.str(5)}  -> {'OK' if good else 'FAIL'}", flush=True)
    if not good:
        break
    ok_upto = pn
print(f"CERTIFIED: Q1({fam}_p x A^{k}) > 0 for every p in [{grid[0][0]}, {ok_upto}]" if ok_upto else "no interval certified")
