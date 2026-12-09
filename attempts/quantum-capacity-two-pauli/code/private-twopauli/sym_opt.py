# Maximize I_c(T_p (x) A_d) over inputs psi on R (x) A (x) Sym(P (x) S), P,S = C^d, where A_d is the
# symmetric-subspace channel (input Sym(C^d (x) C^d), Bob gets P, Eve gets S).  For swap-symmetric psi,
#   I_c = S(BP) - S(ES) = (1/2) G,   G = [S(BS)-S(ES)] + [S(BP)-S(EP)]  (SSW conditional form).
# Real amplitudes.  Usage: python3 sym_opt.py dR d p0 dp p1
import numpy as np, sys
from scipy.optimize import minimize
from qss_opt import iso
from qssG_opt import G_and_grad


def sym(x, dR, d):
    t = x.reshape(dR, d, d, 2)            # index order r, p, s, a  (G_and_grad wants r,p,s,A)
    return (t + t.transpose(0, 2, 1, 3)) / 2


def obj(x, dR, d, V):
    psi = sym(x, dR, d).ravel().astype(complex)
    v, g = G_and_grad(psi, d, d, V, dR=dR)
    g = sym(g.real, dR, d).ravel()        # adjoint of the (self-adjoint) symmetrizer
    return -v, -g


def best(p, dR, d, trials=30, seed=1, x0s=None, V=None):
    V = iso(p) if V is None else V
    rng = np.random.default_rng(seed)
    b, bx = -np.inf, None
    for x0 in list(x0s or []) + [rng.normal(size=dR * d * d * 2) for _ in range(trials)]:
        res = minimize(obj, x0, args=(dR, d, V), jac=True, method='L-BFGS-B',
                       options={'maxiter': 20000, 'gtol': 1e-14, 'ftol': 1e-17})
        if -res.fun > b:
            b, bx = -res.fun, res.x
    return b, bx


if __name__ == "__main__":
    dR, d = int(sys.argv[1]), int(sys.argv[2])
    p0, dp, p1 = map(float, sys.argv[3:6])
    b, bx = best(p0, dR, d, trials=40)
    p = p0
    while p <= p1 + 1e-12:
        rng = np.random.default_rng(int(p * 1e6))
        b, bx = best(p, dR, d, trials=0, x0s=[bx] + [bx + 1e-2 * rng.normal(size=bx.size) for _ in range(4)])
        print(f"{p:.4f} G={b:.6e}", flush=True)
        if b < 1e-12:
            break
        np.save(f"S_dR{dR}_d{d}_{p:.4f}.npy", sym(bx, dR, d).ravel())
        p += dp
