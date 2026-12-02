"""Float thresholds of a fixed rotated-frame code zero-padded to n qubits (psi_n[s] = psi[s], s < len(psi)),
channel N'_p = (1-p, p/2, p/2, 0).  Numerical evidence only.
usage: python pad_scan.py state.npy p_lo p_hi n1 n2 ..."""
import sys, os
import numpy as np
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import paulicoh as pc
v = np.load(sys.argv[1]); lo, hi = float(sys.argv[2]), float(sys.argv[3])
for n in map(int, sys.argv[4:]):
    psi = np.zeros((2, n + 1), complex); m = min(n + 1, v.shape[1]); psi[:, :m] = v[:, :m]; psi /= np.linalg.norm(psi)
    f = lambda p: pc.coh_info_stream(n, (1 - p, p / 2, p / 2, 0.0), psi)
    flo, fhi = f(lo), f(hi)
    th = brentq(f, lo, hi, xtol=1e-7) if flo > 0 > fhi else None
    print(f'n={n:3d}  I_c({lo})={flo:+.3e}  I_c({hi})={fhi:+.3e}  threshold={th}', flush=True)
