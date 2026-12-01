"""Maximize I_c(rho, N_p^{(x)n}) over rank-two inputs supported on Sym^n(C^2) (L-BFGS, analytic gradient),
then locate the state's zero of I_c in p by bisection.

usage: python3 optimize.py n p_target [restarts] [seed] [init.npy]
writes best state to states/n{n}_p{p_target}.npy  (complex array (2, n+1), Dicke coefficients)
"""
import sys, os, time
import numpy as np
from scipy.optimize import minimize, brentq
from symcoh import build_L, coh_info

def product_dicke(n, theta, phi):
    from math import comb
    s = np.arange(n + 1)
    c, d = np.cos(theta / 2), np.exp(1j * phi) * np.sin(theta / 2)
    return np.array([np.sqrt(comb(n, k)) * c ** (n - k) * d ** k for k in s])

def pack(psi): return np.concatenate([psi.real.ravel(), psi.imag.ravel()])
def unpack(x, n):
    h = x.size // 2
    return (x[:h] + 1j * x[h:]).reshape(2, n + 1)

def objective(x, Ls, n):
    v = unpack(x, n); N = np.linalg.norm(v); psi = v / N
    f, g = coh_info(Ls, psi, grad=True)
    gv = (g - np.real(np.vdot(psi, g)) * psi) / N
    G = 2 * gv
    return -f, -np.concatenate([G.real.ravel(), G.imag.ravel()])

def optimize_state(n, p, x0, maxiter=3000):
    Ls = build_L(n, p)
    r = minimize(objective, x0, args=(Ls, n), jac=True, method='L-BFGS-B',
                 options=dict(maxiter=maxiter, maxfun=maxiter * 2, ftol=1e-15, gtol=1e-12))
    psi = unpack(r.x, n); psi /= np.linalg.norm(psi)
    return psi, -r.fun

def state_threshold(n, psi, lo, hi, tol=1e-9):
    f = lambda p: coh_info(build_L(n, p), psi)
    if f(lo) <= 0 or f(hi) >= 0: return None
    return brentq(f, lo, hi, xtol=tol)

def random_init(n, rng, kind):
    if kind == 'random':
        v = rng.normal(size=(2, n + 1)) + 1j * rng.normal(size=(2, n + 1))
    else:  # non-orthogonal product mixture (Bhalerao-Leditzky type) with noise
        th = rng.uniform(0.5, 1.2); ph = rng.uniform(-np.pi, np.pi)
        v = np.array([product_dicke(n, th, ph), product_dicke(n, np.pi - th, ph + np.pi / 2 + rng.normal(0, .1))])
        v = v + 0.05 * (rng.normal(size=v.shape) + 1j * rng.normal(size=v.shape))
    return pack(v / np.linalg.norm(v))

if __name__ == '__main__':
    n = int(sys.argv[1]); p = float(sys.argv[2])
    restarts = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    init = sys.argv[5] if len(sys.argv) > 5 else None
    rng = np.random.default_rng(seed)
    os.makedirs('states', exist_ok=True)
    best = (-np.inf, None)
    for r in range(restarts):
        t = time.time()
        if init is not None and r == 0:
            v = np.load(init)
            if v.shape[1] != n + 1:  # embed shorter state by padding (crude warm start)
                w = np.zeros((2, n + 1), complex); off = (n + 1 - v.shape[1]) // 2
                w[:, off:off + v.shape[1]] = v; v = w
            x0 = pack(v)
        else:
            x0 = random_init(n, rng, 'random' if r % 2 else 'product')
        psi, val = optimize_state(n, p, x0)
        print(f"n={n} p={p} restart {r}: Ic={val:.3e}  ({time.time()-t:.0f}s)", flush=True)
        if val > best[0]: best = (val, psi)
    val, psi = best
    np.save(f'states/n{n}_p{p}.npy', psi)
    if val > 0:
        th = state_threshold(n, psi, p, min(p + 0.01, 0.3333))
        print(f"BEST n={n}: Ic({p})={val:.6e}, state threshold p*={th}")
    else:
        print(f"BEST n={n}: Ic({p})={val:.6e} (not positive)")
