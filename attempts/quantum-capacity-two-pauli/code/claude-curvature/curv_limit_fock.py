"""Bosonic-limit analogue of Test 3: DeltaJ(0) = -4 f''(0) for Fock pairs (|a>, |b>) through the limit channel
(two-Pauli Y pole, or depolarizing thermal attenuator).  usage: python curv_limit_fock.py {twopauli|depol} p M"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bosonic as bo
chan, p, M = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
ch = bo.Channel(*(bo.two_pauli_Ypole(p) if chan == 'twopauli' else bo.depol_limit(p)), M, M + 80)
e = np.eye(M + 1)
def dJ(a, b, h=1e-3):
    f = lambda r: bo.coh_info(ch, np.stack([np.sqrt((1 + r) / 2) * a, np.sqrt((1 - r) / 2) * b])) * np.log(2)
    v = [f(k * h) for k in (-2, -1, 0, 1, 2)]
    return -4 * (-v[0] + 16 * v[1] - 30 * v[2] + 16 * v[3] - v[4]) / (12 * h * h)
best = (-np.inf, None)
for a in range(0, M + 1, 2):
    for b in range(a + 1, M + 1, 3):
        v = dJ(e[a], e[b])
        if v > best[0]: best = (v, (a, b))
print(f'{chan} p={p} M={M}: max over Fock pairs of DeltaJ(0) = {best[0]:+.4e} at {best[1]}')
