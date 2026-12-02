"""Optimize finite-rank codes for the bosonic limit channel (L-BFGS, analytic gradient, random restarts).
usage: python opt_limit.py {twopauli|depol} p M R nstarts [seed] [init.npy]
prints best I_c (bits) and saves the best code to limit_<chan>_p<p>_M<M>_R<R>.npy
"""
import sys, os
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bosonic as bo

chan, p, M, R, ns = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
seed = int(sys.argv[6]) if len(sys.argv) > 6 else 0
init = np.load(sys.argv[7]) if len(sys.argv) > 7 else None
par = bo.two_pauli_Ypole(p) if chan == 'twopauli' else bo.depol_limit(p)
ch = bo.Channel(*par, M, M + 60)
print('tau, g =', par, ' Gaussian I_c(inf energy) =', bo.gaussian_Ic_inf(*par), flush=True)
rng = np.random.default_rng(seed)


def f(x):
    psi = (x[:R * (M + 1)] + 1j * x[R * (M + 1):]).reshape(R, M + 1)
    I, g = bo.coh_info(ch, psi, grad=True)
    g = g.reshape(-1)
    return -I, -2 * np.concatenate([g.real, g.imag])


best = (-1e9, None)
for st in range(ns):
    if init is not None and st == 0:
        z = np.zeros((R, M + 1), complex); m = min(M + 1, init.shape[1]); r = min(R, init.shape[0])
        z[:r, :m] = init[:r, :m]
        z += 1e-6 * (rng.normal(size=z.shape) + 1j * rng.normal(size=z.shape))
    else:
        # mod-R rotation-symmetric-ish random start: codeword i supported on Fock levels = i mod R, decaying tails
        z = np.zeros((R, M + 1), complex)
        sc = rng.uniform(2, M / 1.5)
        for i in range(R):
            for j in range(i, M + 1, R):
                z[i, j] = rng.normal() * np.exp(-((j - sc) / (0.3 * M)) ** 2)
        z += 0.05 * (rng.normal(size=z.shape) + 1j * rng.normal(size=z.shape))
    x0 = np.concatenate([z.real.ravel(), z.imag.ravel()])
    res = minimize(f, x0, jac=True, method='L-BFGS-B', options=dict(maxiter=3000, gtol=1e-12, ftol=1e-15))
    I = -res.fun
    print(f'start {st}: I_c = {I:.9e}  ({res.nit} it)', flush=True)
    if I > best[0]:
        best = (I, res.x)
x = best[1]
psi = (x[:R * (M + 1)] + 1j * x[R * (M + 1):]).reshape(R, M + 1)
psi /= np.linalg.norm(psi)
print(f'BEST I_c = {best[0]:.9e}   trace loss {ch.trace_loss(psi):.2e}')
np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'limit_{chan}_p{p}_M{M}_R{R}.npy'), psi)
