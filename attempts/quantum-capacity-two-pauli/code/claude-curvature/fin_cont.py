"""Finite-n L-BFGS p-continuation for rank-two Sym^n inputs, rotated two-Pauli channel N'_p = (1-p, p/2, p/2, 0).
usage: python fin_cont.py n p_start p_step init.npy out_prefix [maxiter]
init is zero-padded (psi_n[s] = init[s]) or truncated to n+1 Dicke levels.  Saves every positive state as
<out_prefix>_n<n>_p<p>.npy.  Float64 numerical optimization only; certification is separate (cert_pauli.py)."""
import sys, os, time
import numpy as np
from scipy.optimize import minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import paulicoh as pc
n, p, step, init, out = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), sys.argv[4], sys.argv[5]
maxit = int(sys.argv[6]) if len(sys.argv) > 6 else 1500
v = np.load(init)
psi = np.zeros((2, n + 1), complex); m = min(n + 1, v.shape[1]); psi[:, :m] = v[:, :m]; psi /= np.linalg.norm(psi)
N1 = n + 1


def opt(p, psi):
    Ls = pc.build_L(n, (1 - p, p / 2, p / 2, 0.0))

    def f(x):
        z = (x[:2 * N1] + 1j * x[2 * N1:]).reshape(2, N1)
        nz = np.linalg.norm(z); u = z / nz
        I, g = pc.coh_info(Ls, u, grad=True)
        g = (g - np.real(np.vdot(u, g)) * u) / nz
        g = g.reshape(-1)
        return -I, -2 * np.concatenate([g.real, g.imag])
    x0 = np.concatenate([psi.real.ravel(), psi.imag.ravel()])
    res = minimize(f, x0, jac=True, method='L-BFGS-B', options=dict(maxiter=maxit, gtol=1e-14, ftol=1e-16))
    z = (res.x[:2 * N1] + 1j * res.x[2 * N1:]).reshape(2, N1)
    return -res.fun, z / np.linalg.norm(z), res.nit


t = time.time()
I, psi, it = opt(p, psi)
print(f'n={n} p={p:.6f}  I_c={I:.6e}  ({it} it, {time.time()-t:.0f}s)', flush=True)
last = None
if I > 0:
    last = p; np.save(f'{out}_n{n}_p{p:.5f}.npy', psi)
while last is not None and step >= 5e-5:
    q = last + step
    t = time.time()
    I2, psi2, it = opt(q, psi)
    print(f'n={n} p={q:.6f}  I_c={I2:.6e}  ({it} it, {time.time()-t:.0f}s)', flush=True)
    if I2 > 1e-10:
        psi, last = psi2, q; np.save(f'{out}_n{n}_p{q:.5f}.npy', psi)
    else:
        step /= 2
print('LAST POSITIVE p =', last)
