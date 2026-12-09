# Same conditional SSW objective G for the depolarizing channel D_p = (1-p) rho + p/3 (X.X+Y.Y+Z.Z).
# Usage: python3 depol_G.py d p0 dp p1
import numpy as np, sys, qssG_opt as Q, qss_opt as O
Y = np.array([[0, -1j], [1j, 0]])
def iso_dep(p):
    K = [np.sqrt(1-p)*O.I2, np.sqrt(p/3)*O.X, np.sqrt(p/3)*Y, np.sqrt(p/3)*O.Z]
    return O.iso(p, K)
Q.iso = iso_dep
d = int(sys.argv[1]); p0, dp, p1 = map(float, sys.argv[2:5]); Q.DR = 2
b, bx = Q.best(p0, d, d, trials=30)
p = p0
while p <= p1 + 1e-12:
    rng = np.random.default_rng(int(p*1e6))
    b, bx = Q.best(p, d, d, trials=0, x0s=[bx] + [bx + 1e-2*rng.normal(size=bx.size) for _ in range(3)])
    print(f"{p:.4f} {b:.6e}", flush=True)
    if b < 1e-12: break
    p += dp
