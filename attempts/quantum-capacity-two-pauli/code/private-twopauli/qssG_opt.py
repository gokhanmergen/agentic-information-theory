# G(psi_{R P S A}) = [S(BS) - S(ES)] + [S(BP) - S(EP)] = I(R;B|S) - I(R;E|S)  for pure psi on R(x)P(x)S(x)A, A = qubit,
# channel = two-Pauli T_p (Stinespring A -> B (x) E, dE = 3).
# With S trivial, G = I(R;B) - I(R;E) for rho_RA = tr_S... (R = purifier).  Usage:
#   python3 qssG_opt.py dP dS p0 dp p1 [dR]     (continuation in p)
import numpy as np, sys
from scipy.optimize import minimize
from qss_opt import iso, ent_log
DR = 2


def G_and_grad(psi, dP, dS, V, dR=None):
    dR = dR or DR
    dE = V.shape[0] // 2
    t = np.vdot(psi, psi).real
    phi = psi.reshape(dR, dP, dS, 2) / np.sqrt(t)
    Vt = V.reshape(2, dE, 2)
    w = np.einsum('beA,rpsA->rpsbe', Vt, phi)          # output vector on P,S,B,E
    val = 0.0
    gw = np.zeros_like(w)                             # d val / d conj(w)  (as operator applied)
    # marginals
    for keep, sgn in [(('s', 'b'), 1), (('s', 'e'), -1), (('p', 'b'), 1), (('p', 'e'), -1)]:
        idx = 'rpsbe'
        a = ''.join(keep); A = a.upper()
        tr = ''.join(c for c in idx if c not in keep)
        M = np.einsum(f'{idx},{"".join(c.upper() if c in keep else c for c in idx)}->{a}{A}', w, w.conj())
        n = int(np.sqrt(M.size)); M2 = M.reshape(n, n)
        S, L = ent_log(M2)
        val += sgn * S
        Lr = (-L).reshape(M.shape)                    # dS = tr(-log M dM)
        # d tr(Lr M) / d conj(w): contract Lr with w on kept indices
        out = ''.join(c.upper() if c in keep else c for c in idx)
        gw += sgn * np.einsum(f'{a}{A},{out}->{idx}', Lr, w)
    # chain to phi then psi
    gphi = np.einsum('beA,rpsbe->rpsA', Vt.conj(), gw).ravel()
    ph = phi.ravel()
    g = (gphi - np.vdot(ph, gphi).real * ph) / np.sqrt(t)
    return val, 2 * g


def obj(x, dP, dS, V):
    n = DR * dP * dS * 2
    psi = x[:n] + 1j * x[n:]
    v, g = G_and_grad(psi, dP, dS, V)
    return -v, -np.concatenate([g.real, g.imag])


def best(p, dP, dS, trials=30, seed=1, x0s=None):
    V = iso(p); rng = np.random.default_rng(seed)
    b, bx = -np.inf, None
    for x0 in list(x0s or []) + [rng.normal(size=2 * DR * dP * dS * 2) for _ in range(trials)]:
        res = minimize(obj, x0, args=(dP, dS, V), jac=True, method='L-BFGS-B',
                       options={'maxiter': 20000, 'gtol': 1e-13, 'ftol': 1e-16})
        if -res.fun > b:
            b, bx = -res.fun, res.x
    return b, bx


if __name__ == "__main__":
    dP, dS = int(sys.argv[1]), int(sys.argv[2])
    p0, dp, p1 = map(float, sys.argv[3:6])
    DR = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    b, bx = best(p0, dP, dS, trials=40)
    p = p0
    while p <= p1 + 1e-12:
        rng = np.random.default_rng(int(p * 1e6))
        b, bx = best(p, dP, dS, trials=0, x0s=[bx] + [bx + 1e-2 * rng.normal(size=bx.size) for _ in range(4)])
        print(f"{p:.4f} {b:.6e}", flush=True)
        if b < 1e-12:
            break
        np.save(f"G_dR{DR}_dP{dP}_dS{dS}_{p:.4f}.npy", bx)
        p += dp
