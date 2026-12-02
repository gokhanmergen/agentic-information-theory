"""DeltaJ_n(0) = -4 f''(0) (5-point difference, h=1e-3) for the Z-repetition pair (|0^n>, |1^n>) and the GHZ pair,
as a function of n, at p = p_curv + 0.005.  usage: python scan_rep_curv.py {depol|twopauli} p n1 n2 ..."""
import sys, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import paulicoh as pc
from test3_curvature import weights
chan, p = sys.argv[1], float(sys.argv[2])
w = weights(chan, p)
def f(n, q0, q1, r):
    return pc.coh_info_stream(n, w, np.stack([np.sqrt((1 + r) / 2) * q0, np.sqrt((1 - r) / 2) * q1])) * np.log(2)
def dJ(n, q0, q1, h=1e-3):
    v = [f(n, q0, q1, k * h) for k in (-2, -1, 0, 1, 2)]
    return -4 * (-v[0] + 16 * v[1] - 30 * v[2] + 16 * v[3] - v[4]) / (12 * h * h)
for n in map(int, sys.argv[3:]):
    e = np.eye(n + 1)
    print(f'n={n:3d}  Z-rep DeltaJ={dJ(n, e[0], e[n]):+.6e}   GHZ DeltaJ={dJ(n, (e[0]+e[n])/2**.5, (e[0]-e[n])/2**.5):+.6e}', flush=True)
