"""Reproduce known values with the same LM machinery (single letter):
 - Z-channel and BEC: acyclic bipartite graph => C_0u = C (Pinsker-Severdjaev 1970);
 - symmetric q-ary typewriter (eps = 1/2): W factorises => C_0u = C = log2(q/2) (Csiszar-Narayan 1995);
 - T_eps with uniform input: inner LM minimum is exactly log2 3 - 1 bits for every eps in (0,1).
"""
from fractions import Fraction as F
import numpy as np
from c0u_core import power, typewriter, lm_float, rationalize_pmf, lm_certified, LN2
from lm_opt import dense, optimise


def capacity_ba(Wd, iters=20000):
    nx = Wd.shape[0]; P = np.full(nx, 1 / nx)
    for _ in range(iters):
        R = P @ Wd
        with np.errstate(divide='ignore', invalid='ignore'):
            D = np.nansum(np.where(Wd > 0, Wd * np.log(Wd / R), 0), axis=1)
        P = P * np.exp(D); P /= P.sum()
    R = P @ Wd
    D = np.nansum(np.where(Wd > 0, Wd * np.log(np.where(Wd > 0, Wd, 1) / R), 0), axis=1)
    return P @ D / np.log(2)


def lm1(W):
    xs, ys, rows = power(W, 1)
    Wd = dense(rows, len(ys))
    return optimise(Wd, 1, restarts=20)[0], capacity_ba(Wd)


Z = [[F(1), F(0)], [F(1, 10), F(9, 10)]]
BEC = [[F(7, 10), F(3, 10), F(0)], [F(0), F(3, 10), F(7, 10)]]
for name, W in [('Z(0.1)', Z), ('BEC(0.3)', BEC), ('T3(1/2)', typewriter(3, F(1, 2))),
                ('T5(1/2)', typewriter(5, F(1, 2)))]:
    a, c = lm1(W)
    print(f'{name:10s} LM1 = {a:.8f}  C = {c:.8f}')
print('log2(3/2) =', np.log2(1.5), ' log2(5/2) =', np.log2(2.5))

# exact uniform-input certificate for T_eps: lower bound log2 3 - 1 (up to 1e-12)
for eps in [F(1, 100), F(3, 10), F(2, 3)]:
    W = typewriter(3, eps); xs, ys, rows = power(W, 1)
    P = [F(1, 3)] * 3
    v, al, be, _, _ = lm_float(np.full(3, 1 / 3), rows, 3, iters=100000, tol=1e-15)
    print('eps', eps, 'uniform-input LM certified:', (lm_certified(P, rows, 3, al, be) / LN2).str(12, radius=True))
