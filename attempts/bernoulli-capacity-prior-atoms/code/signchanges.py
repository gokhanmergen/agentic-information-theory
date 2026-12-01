#!/usr/bin/env python3
"""For the numerically computed pi*_n (kkt_continuation.py, n <= 75) compare k_n with the
Bernstein sign-change bound 2 + floor(S_n/2), where S_n = number of sign changes of
    c_t = n/(t(n-t)) - Delta^2 log m(t-1),  t = 0..n (c_0=c_n>0),   m(s) = E_pi[Theta^s (1-Theta)^(n-s)]
(Claim 3 of the attempt).  Also fits log k_n against log n.  Floating point only.
Usage: python signchanges.py NMAX > table.csv"""
import sys, math
import numpy as np
from scipy.special import gammaln
import kkt_continuation as kc

def logm(n, th, w):
    s = np.arange(n + 1)
    LA = kc.logbinom_matrix(n, th) - (gammaln(n + 1) - gammaln(s + 1) - gammaln(n - s + 1))[None, :]
    return kc.logmix(LA, w)          # log m(s)

def signchanges(n, th, w):
    if n < 2:
        return 0
    lm = logm(n, th, w)
    t = np.arange(1, n)
    c = n / (t * (n - t)) - (lm[2:] - 2 * lm[1:-1] + lm[:-2])
    c = np.concatenate([[1.0], c, [1.0]])     # c_0 = c_n = n > 0 (scaled)
    sg = np.sign(c[np.abs(c) > 1e-12 * np.abs(c).max()])
    return int(np.sum(sg[1:] != sg[:-1]))

if __name__ == "__main__":
    nmax = int(sys.argv[1])
    th = np.array([0.0, 1.0]); w = np.array([0.5, 0.5])
    print("n,k,C_bits,kkt_grid_gap_nats,S_n,bound_2_plus_S_over_2,atoms_le_half")
    for n in range(1, nmax + 1):
        th, w, V, res, gap = kc.solve_n(n, th, w)
        S = signchanges(n, th, w)
        half = " ".join("%.6f" % x for x in th[th <= 0.5 + 1e-12])
        print("%d,%d,%.12f,%.1e,%d,%d,%s" % (n, len(th), V / math.log(2), gap, S, 2 + S // 2, half), flush=True)
