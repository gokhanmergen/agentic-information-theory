"""p-continuation search for rank-two Sym^n inputs with positive coherent information through D_p^{(x)n}
(L-BFGS with analytic gradient; adapted from attempts/quantum-capacity-two-pauli/code/symmetric-rank2/).

usage: python3 continuation.py n p_start p_step out.npy init.npy [init2.npy ...]
Inits are .npy (complex (2, n'+1) Dicke coefficients) or .pt (Agarwal et al. files); if n' < n they are
embedded at offsets 0, (n-n')//2, n-n' by zero padding.  The best state at p_start is re-optimized at
p_start + step, + 2 step, ... (warm start) while I_c > 0, halving the step on failure (down to min_step).
"""
import sys, os, time
import numpy as np
from scipy.optimize import minimize, brentq
from paulicoh import build_L, coh_info, load_pt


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


def optimize_state(n, p, x0, maxiter=int(os.environ.get("MAXIT", 1500)), Ls=None):
    Ls = Ls if Ls is not None else build_L(n, p)
    r = minimize(objective, x0, args=(Ls, n), jac=True, method='L-BFGS-B',
                 options=dict(maxiter=maxiter, maxfun=maxiter * 2, ftol=1e-15, gtol=1e-12))
    psi = unpack(r.x, n); psi /= np.linalg.norm(psi)
    return psi, -r.fun


def load_any(f):
    v = load_pt(f) if f.endswith('.pt') else np.load(f)
    return np.asarray(v).reshape(2, -1)


if __name__ == '__main__':
    n = int(sys.argv[1]); p = float(sys.argv[2]); step = float(sys.argv[3]); out = sys.argv[4]
    min_step = 2e-6
    inits = []
    for f in sys.argv[5:]:
        v = load_any(f); d = n + 1 - v.shape[1]
        for off in sorted(set([0, d // 2, d])):
            w = np.zeros((2, n + 1), complex); w[:, off:off + v.shape[1]] = v
            inits.append((f'{f.split("/")[-1][:40]}@{off}', pack(w / np.linalg.norm(w))))
    Ls = build_L(n, p)
    best = (-np.inf, None, None)
    for name, x0 in inits:
        t = time.time()
        psi, val = optimize_state(n, p, x0, Ls=Ls)
        print(f'n={n} p={p:.6f} init {name}: Ic={val:.4e} ({time.time()-t:.0f}s)', flush=True)
        if val > best[0]: best = (val, psi, name)
    val, psi, name = best
    if val <= 0:
        print('no positive state at p_start'); sys.exit()
    np.save(out, psi); best_p = p
    while step >= min_step:
        q = best_p + step
        t = time.time()
        psi2, val2 = optimize_state(n, q, pack(psi))
        print(f'n={n} p={q:.7f}: Ic={val2:.4e} ({time.time()-t:.0f}s)', flush=True)
        if val2 > 0:
            psi, best_p = psi2, q
            np.save(out, psi)
        else:
            step /= 2
    f = lambda pp: coh_info(build_L(n, pp), psi)
    th = brentq(f, best_p, best_p + 0.003, xtol=1e-9) if f(best_p + 0.003) < 0 else None
    print(f'FINAL n={n}: positive at p={best_p:.7f}; saved-state threshold {th}', flush=True)
