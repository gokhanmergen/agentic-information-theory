"""Sweep N(A) for the peak-constrained DTPC (lam0 given), print one line per A."""
import sys, time
import numpy as np
from support_size_numerics import solve, LN2
lam0 = float(sys.argv[1])
for A in [float(a) for a in sys.argv[2:]]:
    t = time.time()
    N, lo, hi, ax, aw, nk = solve(A, lam0, verbose=False)
    print(f"A={A:g} lam0={lam0:g} N={N} N_kkt={nk} C={lo / LN2:.12f} gap={(hi - lo) / LN2:.1e} "
          f"N/sqrt(A lnA)={N / np.sqrt(A * np.log(A)):.4f} N/A^0.71={N / A ** 0.71:.4f} t={time.time() - t:.0f}s "
          f"atoms_r={np.round(2 * np.sqrt(ax + lam0), 3).tolist()}", flush=True)
