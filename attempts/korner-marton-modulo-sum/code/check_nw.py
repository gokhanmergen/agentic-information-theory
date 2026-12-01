"""Independent check of the Nair-Wang envelope: directly minimise
H(Z|U) - H(Y|U) over binary U (U - X - Y), by dense search over the two
posteriors P(X=0|U=u) in [0,1] that average to P(X=0) (Caratheodory: 2 points suffice)."""
import numpy as np
from km_bounds import nw_one_side, basic, hvec
rng = np.random.default_rng(11)
for _ in range(6):
    T = rng.dirichlet(np.ones(4)).reshape(2, 2)
    x0 = T[0].sum(); c = T[0, 0] / x0; d = T[1, 1] / (1 - x0)
    g = np.linspace(0, 1, 2001)
    F = hvec(g * c + (1 - g) * (1 - d)) - hvec(g * c + (1 - g) * d)  # H(Y)-H(Z) at P(X=0)=g
    lo = g[g <= x0]; hi = g[g >= x0]
    L, Hh = np.meshgrid(lo, hi, indexing="ij")
    with np.errstate(divide="ignore", invalid="ignore"):
        lam = np.where(Hh > L, (Hh - x0) / (Hh - L), 1.0)
    FL = np.interp(L, g, F); FH = np.interp(Hh, g, F)
    best = np.max(lam * FL + (1 - lam) * FH)
    direct = basic(T)["SW"] - best
    print("NW_x envelope %.6f   direct 2-point search %.6f" % (nw_one_side(T), direct))
