"""Float evaluation of I_c(rho, N_p^{(x)n}) for a fixed saved state over a grid of p (numerical evidence only).
usage: python3 scan.py state.npy p_lo p_hi steps
"""
import sys
import numpy as np
from symcoh import build_L, coh_info

psi = np.load(sys.argv[1]); n = psi.shape[1] - 1
lo, hi, k = float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
for p in np.linspace(lo, hi, k):
    print(f'n={n} p={p:.6f} Ic={coh_info(build_L(n, p), psi):+.6e}')
