"""Certify k-letter LM (and Forney) lower bounds on C_0u for the ternary
typewriter T_eps:  W(x|x) = 1-eps, W(x+1 mod 3|x) = eps.

Usage:  python certify.py            (runs the optimiser + certificate table)
        python certify.py --check    (re-certifies the stored input pmfs in
                                      results_typewriter.json without optimising)

For each (eps, k) the input pmf P on {0,1,2}^k is found heuristically
(lm_opt.optimise), ROUNDED TO AN EXACT RATIONAL PMF (denominator 10^9), and
then the bound is evaluated in arb ball arithmetic (c0u_core.lm_certified):
the reported 'cert_lo' is a rigorous lower bound, in bits per channel use, on
(1/k) * min{ I(Q) : supp Q in supp(W^k), Q_X = P, Q_Y = P W^k }  <=  C_0u(T_eps).
"""
import json
import sys
import time
from fractions import Fraction as F

import numpy as np

from c0u_core import (typewriter, power, rationalize_pmf, lm_float,
                      lm_certified, forney_certified, LN2)
from lm_opt import dense, optimise

EPS = [F(3, 10), F(1, 4), F(1, 5), F(7, 20), F(2, 5), F(3, 20), F(1, 10), F(1, 100),
       F(9, 20)]
OUT = 'results_typewriter.json'


def h2(e):
    e = float(e)
    return -e * np.log2(e) - (1 - e) * np.log2(1 - e)


def certify_one(eps, k, P_float):
    W = typewriter(3, eps)
    xs, ys, rows = power(W, k)
    ny = len(ys)
    P = rationalize_pmf(P_float)
    Pf = np.array([float(p) for p in P])
    val, alpha, beta, _, _ = lm_float(Pf, rows, ny, iters=200000, tol=1e-15)
    cert = lm_certified(P, rows, ny, alpha, beta) / (k * LN2)
    forn = forney_certified(P, rows, ny) / (k * LN2)
    lo = float(cert.mid() - cert.rad())
    return {
        'eps': str(eps), 'k': k,
        'P': {''.join(map(str, xs[i])): str(P[i]) for i in range(len(P)) if P[i] > 0},
        'float_lm_bits': val / k / np.log(2),
        'cert_lm_ball': cert.str(15, radius=True),
        'cert_lo': np.nextafter(lo, -np.inf),
        'forney_ball': forn.str(15, radius=True),
    }


def main():
    if '--check' in sys.argv:
        data = json.load(open(OUT))
        for r in data:
            W = typewriter(3, F(r['eps']))
            xs, _, _ = power(W, r['k'])
            keys = [''.join(map(str, x)) for x in xs]
            P = [float(F(r['P'].get(s, '0'))) for s in keys]
            rr = certify_one(F(r['eps']), r['k'], P)
            assert rr['cert_lo'] >= r['cert_lo'] - 1e-12, (r, rr)
            print(r['eps'], r['k'], rr['cert_lm_ball'])
        print('all stored certificates re-verified')
        return
    res = []
    restarts = {1: 20, 2: 80, 3: 30}
    for eps in EPS:
        cands = {}
        for k in (1, 2, 3):
            t = time.time()
            W = typewriter(3, eps)
            xs, ys, rows = power(W, k)
            init = [np.full(3 ** k, 3.0 ** -k)]
            for a in range(1, k):
                for P1 in cands[a]:
                    for P2 in cands[k - a]:
                        init.append(np.kron(P1, P2))
            v, P = optimise(dense(rows, len(ys)), k, restarts=restarts[k], seed=k,
                            init=init)
            cands[k] = [P] + ([np.array([0, .5, .5]), np.full(3, 1 / 3)] if k == 1 else [])
            r = certify_one(eps, k, P)
            r['C_shannon'] = float(np.log2(3) - h2(eps))
            res.append(r)
            print(f"eps={float(eps):.2f} k={k} LM={r['float_lm_bits']:.7f} "
                  f"cert_lo={r['cert_lo']:.7f} supp={len(r['P'])} {time.time()-t:.0f}s",
                  flush=True)
            json.dump(res, open(OUT, 'w'), indent=1)

if __name__ == '__main__':
    main()
