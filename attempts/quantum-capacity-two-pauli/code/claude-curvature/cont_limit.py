"""p-continuation of rank-R code optimization in the bosonic limit channel (two-Pauli Y pole, or depolarizing).
usage: python cont_limit.py {twopauli|depol} M p_start p_step init.npy out_prefix
Warm-starts from init (rows = codewords, Fock/Dicke amplitudes from the pole), L-BFGS at each p while I_c > 0,
halving the step on failure (min 2e-5).  Saves the last positive code to <out_prefix>_p<p>.npy."""
import sys, os
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bosonic as bo
chan, M, p, step, init, out = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5], sys.argv[6]
v = np.load(init); R = v.shape[0]
z = np.zeros((R, M + 1), complex); m = min(M + 1, v.shape[1]); z[:, :m] = v[:, :m]
def opt(p, z):
    ch = bo.Channel(*(bo.two_pauli_Ypole(p) if chan == 'twopauli' else bo.depol_limit(p)), M, M + 70)
    def f(x):
        psi = (x[:R * (M + 1)] + 1j * x[R * (M + 1):]).reshape(R, M + 1)
        I, g = bo.coh_info(ch, psi, grad=True); g = g.reshape(-1)
        return -I, -2 * np.concatenate([g.real, g.imag])
    x0 = np.concatenate([z.real.ravel(), z.imag.ravel()])
    res = minimize(f, x0, jac=True, method='L-BFGS-B', options=dict(maxiter=4000, gtol=1e-13, ftol=1e-16))
    psi = (res.x[:R * (M + 1)] + 1j * res.x[R * (M + 1):]).reshape(R, M + 1); psi /= np.linalg.norm(psi)
    return -res.fun, psi, ch.trace_loss(psi)
I, z, tl = opt(p, z)
print(f'p={p:.6f}  I_c={I:.6e}  trunc={tl:.1e}', flush=True)
last = p if I > 0 else None
if last: np.save(f'{out}_p{p:.5f}.npy', z)
while I > 0 and step >= 2e-5:
    q = last + step
    I2, z2, tl = opt(q, z)
    print(f'p={q:.6f}  I_c={I2:.6e}  trunc={tl:.1e}', flush=True)
    if I2 > 1e-9:
        z, last = z2, q; np.save(f'{out}_p{q:.5f}.npy', z)
    else:
        step /= 2
print('LAST POSITIVE p =', last)
