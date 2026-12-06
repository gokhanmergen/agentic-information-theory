"""Check two asymptotic predictions on exact optimizers (lam0 = 0):
 (a) C_A (nats) - [ln L - 0.5 ln(2 pi e)], L = 2 sqrt(A): should be O(1/L), so L*(diff) bounded;
 (b) e^{C_A} * (weight of the k-th smallest atom) and its position in r = 2 sqrt(x)
     should converge as A grows (peak-independent limiting measure v_lambda)."""
import sys
import numpy as np
from support_size_numerics import solve
for A in [float(a) for a in sys.argv[1:]]:
    N, lo, hi, ax, aw, nk = solve(A, 0.0, verbose=False)
    L = 2 * np.sqrt(A)
    diff = lo - (np.log(L) - 0.5 * np.log(2 * np.pi * np.e))
    o = np.argsort(ax)
    first = [(round(2 * np.sqrt(ax[i]), 3), round(np.exp(lo) * aw[i], 4)) for i in o[:5]]
    print(f"A={A:g} N={N} C_nats={lo:.6f} C-(lnL-h0)={diff:.4f} L*diff={L * diff:.3f}  "
          f"first atoms (r, e^C w): {first}", flush=True)
