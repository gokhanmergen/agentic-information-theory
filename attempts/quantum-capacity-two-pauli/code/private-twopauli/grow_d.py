# Continuation in p at larger d, starting from a smaller-d solution zero-padded (P,S) plus noise.
# Usage: python3 grow_d.py src.npy d_src d_new p0 dp p1
import numpy as np, sys, qssG_opt as Q
src, ds, dn = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); p0, dp, p1 = map(float, sys.argv[4:7])
Q.DR = 2
x = np.load(src); n = 2 * ds * ds * 2
psi = (x[:n] + 1j * x[n:]).reshape(2, ds, ds, 2)
big = np.zeros((2, dn, dn, 2), complex); big[:, :ds, :ds, :] = psi
rng = np.random.default_rng(7)
big += 1e-3 * (rng.normal(size=big.shape) + 1j * rng.normal(size=big.shape))
bx = np.concatenate([big.real.ravel(), big.imag.ravel()])
p = p0
while p <= p1 + 1e-12:
    b, bx = Q.best(p, dn, dn, trials=0, x0s=[bx] + [bx + 1e-3 * rng.normal(size=bx.size) for _ in range(2)])
    print(f"{p:.4f} {b:.6e}", flush=True)
    if b < 1e-12: break
    np.save(f"G_dR2_dP{dn}_dS{dn}_{p:.4f}.npy", bx)
    p += dp
