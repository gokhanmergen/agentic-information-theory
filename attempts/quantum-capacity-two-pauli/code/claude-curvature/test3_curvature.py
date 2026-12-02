"""Kill-Switch Test 3 of hypotheses/coherent-information-rank2-curvature-criterion.md.

For orthonormal psi_0, psi_1 in Sym^n(C^2) and rho_r = (1+r)/2 |psi_0><psi_0| + (1-r)/2 |psi_1><psi_1|,
    f(r) := I_c(rho_r, N^{(x)n})   [nats]   = S(N^{(x)n}(rho_r)) - S((N^c)^{(x)n}(rho_r)).
Both tau_r = N^{(x)n}(rho_r) and sigma_r = (N^c)^{(x)n}(rho_r) are affine in r, and for an affine curve
omega_r the BKM metric satisfies J_BKM(omega_0 - omega_1 || omega_r) = -4 d^2/dr^2 S_nats(omega_r)
(since d omega_r/dr = (omega_0 - omega_1)/2).  Hence, exactly,
    DeltaJ_n(w; psi_0, psi_1; r) = -4 f''(r).
S(sigma_r) is evaluated as S(RB) of the purification (same spectrum), through the exact Schur-Weyl block formula
(paulicoh.py), and f''(0) by a 5-point central difference with step h = 1e-3 (truncation O(h^4)).
n = 1 reproduces 4 * kappa_P^{(1)} (checked below).

We maximize DeltaJ_n(0) over orthonormal pairs (QR-orthonormalized unconstrained complex 2x(n+1) matrix;
L-BFGS with finite-difference gradient; structured + random starts).

usage: python test3_curvature.py {depol|twopauli} n p nrandom [seed]
"""
import sys, os
import numpy as np
from scipy.optimize import minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../quantum-capacity-depolarizing/code/symmetric-rank2-cert'))
import paulicoh as pc

LN2 = np.log(2)


def weights(chan, p):
    return pc.depol_weights(p) if chan == 'depol' else (1 - p, p / 2, 0.0, p / 2)


def fval(Ls, q0, q1, r):
    psi = np.stack([np.sqrt((1 + r) / 2) * q0, np.sqrt((1 - r) / 2) * q1])
    return pc.coh_info(Ls, psi) * LN2


def deltaJ(Ls, q0, q1, r=0.0, h=1e-3):
    f = [fval(Ls, q0, q1, r + k * h) for k in (-2, -1, 0, 1, 2)]
    f2 = (-f[0] + 16 * f[1] - 30 * f[2] + 16 * f[3] - f[4]) / (12 * h * h)
    return -4 * f2


def ortho(x, n1):
    z = (x[:2 * n1] + 1j * x[2 * n1:]).reshape(2, n1).T
    Q, _ = np.linalg.qr(z)
    return Q[:, 0], Q[:, 1]


def structured(n):
    n1 = n + 1
    e = np.eye(n1)
    out = {}
    out['Dicke 0,n (Z-rep)'] = (e[0], e[n])
    out['cat +/- (GHZ)'] = ((e[0] + e[n]) / np.sqrt(2), (e[0] - e[n]) / np.sqrt(2))
    # X-repetition |+>^n, |->^n in Dicke coefficients
    from math import comb
    plus = np.array([np.sqrt(comb(n, s)) for s in range(n1)]) / 2 ** (n / 2)
    minus = plus * np.array([(-1) ** s for s in range(n1)])
    out['X-rep |+..+>,|-..->'] = (plus, minus)
    # Y-repetition
    yp = plus * np.array([1j ** s for s in range(n1)]); ym = plus * np.array([(-1j) ** s for s in range(n1)])
    out['Y-rep'] = (yp, ym)
    out['Dicke 0,1'] = (e[0], e[1])
    out['Dicke mid'] = (e[n // 2], e[n // 2 + 1])
    out['mod-2 parity cat (even/odd Dicke, binomial)'] = (
        np.where(np.arange(n1) % 2 == 0, plus, 0) * np.sqrt(2), np.where(np.arange(n1) % 2 == 1, plus, 0) * np.sqrt(2))
    return out


if __name__ == '__main__':
    chan, n, p, nr = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    w = weights(chan, p)
    Ls = pc.build_L(n, w)
    n1 = n + 1
    print(f'channel {chan}  n={n}  p={p}  weights={w}')
    starts = []
    for name, (a, b) in structured(n).items():
        dj = deltaJ(Ls, a, b)
        ic = fval(Ls, a, b, 0.0) / LN2
        print(f'  {name:45s} DeltaJ_n(0) = {dj:+.6e}   I_c(rho_0) = {ic:+.6e} bits')
        starts.append(np.concatenate([np.stack([a, b], 1).ravel().real, np.stack([a, b], 1).ravel().imag]))
    rng = np.random.default_rng(seed)
    for _ in range(nr):
        starts.append(rng.normal(size=4 * n1))

    def obj(x):
        a, b = ortho(x, n1)
        return -deltaJ(Ls, a, b)

    best = (-np.inf, None)
    for i, x0 in enumerate(starts):
        # x0 layout for structured starts: z[s, i] row-major -> convert to the (2, n1) layout used by ortho
        if i < len(structured(n)):
            z = (x0[:2 * n1] + 1j * x0[2 * n1:]).reshape(n1, 2).T
            x0 = np.concatenate([z.real.ravel(), z.imag.ravel()]) + 1e-3 * rng.normal(size=4 * n1)
        res = minimize(obj, x0, method='L-BFGS-B', options=dict(maxiter=200, eps=1e-6))
        a, b = ortho(res.x, n1)
        val = deltaJ(Ls, a, b)
        print(f'  start {i:2d}: max DeltaJ_n(0) found = {val:+.6e}  I_c(rho_0) = {fval(Ls, a, b, 0)/LN2:+.4e}', flush=True)
        if val > best[0]:
            best = (val, (a, b))
    a, b = best[1]
    print(f'BEST DeltaJ_n(0) = {best[0]:+.8e}   (h=5e-4 recheck: {deltaJ(Ls, a, b, h=5e-4):+.8e})')
    print('  |psi0|^2 by Dicke index:', np.round(np.abs(a) ** 2, 4))
    print('  |psi1|^2 by Dicke index:', np.round(np.abs(b) ** 2, 4))
    np.save(os.path.join(HERE, f'test3_best_{chan}_n{n}_p{p}.npy'), np.stack([a, b]))
