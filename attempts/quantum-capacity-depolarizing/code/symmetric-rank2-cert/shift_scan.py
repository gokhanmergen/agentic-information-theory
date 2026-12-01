"""Float threshold of the 'Dicke-shifted' embedding of a rank-two Sym^n0 state into Sym^n:
psi_n[s + (n - n0)] = psi_n0[s] (zero padding at the low-weight end), for a range of n.
Numerical evidence only.  usage: python3 shift_scan.py state.npy n_min n_max [p_lo p_hi [n_step]]"""
import sys, time
import numpy as np
from scipy.optimize import brentq
from paulicoh import coh_info_stream

v = np.load(sys.argv[1]); n0 = v.shape[1] - 1
lo, hi = (float(sys.argv[4]), float(sys.argv[5])) if len(sys.argv) > 5 else (0.1946, 0.1960)


def shifted(n, d=None):
    d = n - n0 if d is None else d
    w = np.zeros((2, n + 1), complex); w[:, d:d + n0 + 1] = v
    return w / np.linalg.norm(w)


if __name__ == '__main__':
    for n in range(int(sys.argv[2]), int(sys.argv[3]) + 1, int(sys.argv[6]) if len(sys.argv) > 6 else 1):
        t = time.time(); psi = shifted(n)
        f = lambda p: coh_info_stream(n, p, psi)
        flo, fhi = f(lo), f(hi)
        th = brentq(f, lo, hi, xtol=2e-8) if flo > 0 > fhi else None
        print(f'n={n} shift={n-n0}  Ic({lo})={flo:+.3e}  threshold p={th}  ({time.time()-t:.0f}s)', flush=True)
